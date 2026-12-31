From Candidate Require Import ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0090 ProofBatch0065 ProofBatch0010 ProofBatch0005 ProofBatch0056 ProofBatch0067 ProofBatch0045 ProofBatch0068 ProofBatch0041 ProofBatch0069 ProofBatch0070 ProofBatch0074 ProofBatch0062 ProofBatch0058 ProofBatch0057 ProofBatch0071 ProofBatch0026 ProofBatch0060 ProofBatch0061 ProofBatch0059 ProofBatch0004 ProofBatch0073 ProofBatch0075 ProofBatch0008 ProofBatch0063 ProofBatch0077 ProofBatch0083 ProofBatch0084 ProofBatch0082 ProofBatch0081 ProofBatch0066 ProofBatch0033 ProofBatch0064 ProofBatch0009 ProofBatch0030 ProofBatch0072 ProofBatch0089 ProofBatch0087 ProofBatch0076 ProofBatch0078 ProofBatch0080 ProofBatch0031 ProofBatch0017 ProofBatch0019 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith Relations.Relation_Operators Relations.
Module QbPd.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG QeF QbC Qcq QhV Qay.
Import alignment.
Import QbPM Qao5 Qg6.
Theorem Yg1Y {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcM addr(record_key_size row)a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yui start fin t Exit).
exact(Yg1H start en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body(Yui start s en Entry Own)).
Qed.
End QbPd.
Module QbPe.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V QhV Qcq Qay QDn QbPc QbPd Qao5 Qg6 Qant.
Lemma Yg1Z {F}(start s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yjf start s ->Yjf start t.
Proof.
intros Same D B(Live&O);injection Same as Mem G;split.
- apply(Ydrr start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(YdsT s t);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-D|unfold Yl in*;now rewrite Mem in V].
+exact O.
Qed.
Import QeS.
Theorem Yg1a {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yg1Z start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(Yg1Z start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRb entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y67 entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;pose proof(Yg1X start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(Yui start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(Yg1Y start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write(Yui start z u eq_refl Oz))as Om.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yg1Z start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QbPe.
Module QbPf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qa0 Qdi QaT Qbl QQ QG QJ Qaf QY Qab Qac QU Qad QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg Qat2 QaP QG Qcz QasS QbV QGx QauQ Qas Qauu QjQ QeN Qf5 QdB Qav4 Qaui Qaut Q47 Qatd QLi QUf Qauv Qate Qauo.
Theorem Yg1b {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones frame f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) -> (forall a,cells frame a ->exists base len,YcL segments records zones base len/\YC base len a) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5Q)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YPg)by(cbn[QGx.YPg map List.In]in*;tauto).
pose proof(Ye7F f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCj en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCk en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCl en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCm en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
assert(EntryDir:Ye8c u frame).
{ refine(YeCW u hp directory key segments(YMr records zones)frame bs pl rows n bo arr tx log builder old fresh(Ye8h u hp directory segments records zones Dir)A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right)base len Sg)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj1(YeA2 _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj2(YeA2 _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8c x frame)by(intros x Here;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeC1 false)x ->Ye8a x frame)by(intros x Here;apply Ye8d;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCG start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run).
intros x Here;exact(YeCS cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbPf.
Module QbPg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qdi QaT Qbl QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP QbI Qfe Qag Qcv Qch QG Qfj Qcz Qu6 Qav Qa7 QasS QatE QbV QauQ Qas Qauu QjQ QeN Qf5 QdB Qav4 QLi QUf QbPf Qoq.
Theorem Yg1c {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->exists stop,Yn z stop/\w2n hp<=w2n stop<=w2n Yy/\ FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\ FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\ forall base len a,YcL segments records zones base len ->YC base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5Q)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Safe:check_marks[]cmd=true/\Yg5 cmd=true/\excludes_site YmH YmR cmd=true/\ keeps_key(strlit "bs")Ydx cmd=true/\keeps_key(strlit "ws")Ynv cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Ws).
destruct(Yh2 cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound))))Run)as(stop&Ptr&Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(Yap _ _(proj1 decoder_keeps_ws)(cmd,u)C Ws _ _ Run)|split;[exact(Yap _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=Y8Y(YC q len)(memory u)).
refine(Yg1b start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End QbPg.
Module QbPh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QQ QG QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP QG Qcz QbV QauQ Qas Qauu QjQ QeN Qf5 QdB Qav4 QLi QUf QbPf QbPg QbPY Qg6.
Theorem Yg1d {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->YcL segments records zones(n2w 88)(w2n bs+80-88) ->Yjf start u ->Yjf start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(Yg1c start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop&Ptr&Grow&Ws&B&Keep).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg1T start u z hp stop bs old fresh _(YcL segments records zones) (proj1 Dir)Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End QbPh.
Module QbPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl QQ QG QJ Qab QU Qad QT QN QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP QG Qcz QbV QauQ Qas Qauu QjQ Qf5 QdB Qav4 QLi QUf QbPf QbPg Qg6 QbPh QVS Qeu.
Theorem Yg1e {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->Yw3 directory records zones floor ->Yjf start u ->Yjf start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(YeYm u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory&Prefix).
refine(Yg1d start en b u z bs pl rows n bo arr tx log builder hp directory(YeYk segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old&fresh&Bl&Tx&Group&Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p&n0&Part&Lo&Hi) &Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End QbPi.
Module QbPj.
Import Qas.
Import Base.
Import words.
Import panSem.
Import Qbh Qau QaT QbC.
Lemma Yg1f {F}(s:state 64 F)bs specs items:List.Forall2(YaV s bs)specs items ->List.NoDup(map Yq items) ->forall x y,List.In x specs ->List.In y specs ->x<>y ->exists r q,List.In r items/\List.In q items/\YaV s bs x r/\YaV s bs y q/\Yq r<>Yq q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(QbC.Ybq s bs more rest y Rows Y)as(pre&q&post&Eq&By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(QbC.Ybq s bs more rest x Rows X)as(pre&r&post&Eq&Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite<-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r&q&Ir&Iq&Bx&By&Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.
Open Scope N_scope.
End QbPj.
Module QbPk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaK Qau.
Open Scope N_scope.
Import QoL QZ Qfk Qa8 QaT Qbh Qbl Qce.
Import alignment.
Import QT Qg7 Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qcy Qbh QbPj.
Lemma Yg1g {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:List.Forall2(YaV s bs)specs items ->List.NoDup(map Yq items) ->Yd6 s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->Yl s bs(record_offset row)=Word(Yq item) ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_&Bind)Ready.
destruct(Yg1f s bs specs items Rows ND row spec Ir Is Ne)as(x&y&Ix&Iy& ((_&X) &_) & ((_&Y) &_) &Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y6H s hp owns items Group)as(G&_).
assert(E:peer=y)by(apply(Ya9 s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End QbPk.
Module QbPl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaK Qau.
Open Scope N_scope.
Import QoL QZ QU Qfk Qa8 Qat Qaa Qg6 QaT QbPI Qbl Qce Qcq Qae.
Import alignment.
Import QT QQ Qg7 Qaa QU Qat Qag Qoq Qgr Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbG QcP QbC QDs QbPk QG Qaf QJ.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yg1h {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in mapped start ->reached QG.entry_call start union_body s ->Ya3 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->record_offset br<>32 ->record_offset br<>72 ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:Yd6 s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yq old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybq s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybq s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye4F start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaJ]) ->br<>spec ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(Yg1g s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaJ);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1A start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yap _ _(proj1 decoder_keeps_ws) (union_body,s)(YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (union_body,s)(YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold YbC;right;right;right;right;right;auto|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End QbPl.
Module QbPm.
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
Import QDs Qau Qa8 Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFO QVa QWU QVW QbPl Qao5 Qg6.
Theorem Yg1i {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:mapped initial ->reached QG.entry_call initial(YO9 off)s ->List.In off[24;8;40;16;48] ->Ya3 s bs pl rows n bo arr tx log builder ->evaluate(YO9 off,s)=(None,t) ->Yjf initial s ->Yjf initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGB off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
apply(Yui initial end_ t Exit).
apply(Yg1h initial en end_ bs pl rows n bo arr tx log builder br tr(Yq target) (Yq source)val M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(Yui initial s en Entry Own).
Qed.
End QbPm.
Module QbPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 QaL Qa0 Qdi QaT Qbl Qcq QZ QQ QG QJ QY Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFO QVa QWU QMw QVW QaD Qj7.
Local Abbreviation body:= (Yh guestFn_merge_tx_into_block).
Import QbPm Qao5 Qg6.
Theorem Yg1j {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:mapped initial ->reached QG.entry_call initial body s ->Ya3 s bs pl rows n bo arr tx log builder ->96<=w2n bs ->Yao s tx 32 storage ->Yl s storage 24=Word(n2w 0) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yjf initial s ->Yjf initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaE p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YO9 off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);pose proof(Yg1i initial st mid bs pl rows n bo arr tx log builder off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;destruct(YeGC initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New&NewSlot&NewCount&K);clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:Yqk u)end.
{ exists tx,storage;destruct G as(h&old&fresh&_&_&_&_&_&_&T&_);exact(conj T(conj Slot Count)). }
exact(Yui initial _ t(Ye4L _ t rv Outer R)Own).
Qed.
End QbPn.
Module QbPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 QaL Qae Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab Qac QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QX2 Qj9 QcX Qai Qan QcY Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QYi QX3 QcX QXj QVL QVv QeD Qeg QbV Qcz Qkn QEK Qai QUq QGx Qfy QZX Qas QUS QeX QZK QCN QyZ QZh QMw QZL.
Import alignment.
Import Qxu QZb QZY QUf QZZ QQd Qcy QcA QWZ Qay QdB Qf5 Qiy Qeu QjQ Qab.
Import Qe3 QbPb QbPe QbPi QbPn Qg6 Qao5.
Theorem Yg1k input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybv=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(Yba,en)=(None,fin) ->Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)+80<=floor ->Yjf start en ->Yjf start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y2w en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YJ _ _ C _ _ B)as Cb.
destruct(YeAa b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybq en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yj b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YSl en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y9m en bo arr idx w W(YMG input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Yjf start y/\Ya3 y bs pl rows n bo arr tx log builder/\Ywf y tx pins/\ YSl y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact(Yui start en(Yj en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YGP Ybs b Q Ycz).
{ intros x out r It Body Good Init.
pose proof Init as(_&Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBC b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
refine(YNu Ycz x Q Cx(fun _=>false)account_scan_writer(YeAb _ x Q Cx _)ltac:(intros q X;discriminate X)Ycz ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay&Gu&Pu&Present&Cell&Current).
unfold YuJ in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&AlignU&LimitU&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:Yjf start result/\exists top more rs zs,w2n h<=w2n top/\Yp1 h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymr result top bs pl rows n bo arr tx log builder more rs zs/\ Ya3 result bs pl rows n bo arr tx log builder/\ Yrr result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFD tx cell pins a ->memory result a=memory u a) /\YL9 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMG input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
split;[exact(Yg1a start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(Yui start(Yj u)u eq_refl InitialReplay))|].
destruct(YeBo u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBe u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
split;[exact(Yg1W input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(Yui start(Yj u)u eq_refl InitialReplay))|].
destruct(YeD7 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YPg map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yst).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yst List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeDO start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9r x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya9 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
*refine(Yg1e start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(Yui start(Yj u)u eq_refl InitialReplay));lia.
*refine(YeCp start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay&top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact(Yui start result(Yj result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(Ye4V u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9e h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDP h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybkl Ybs b Q outer_guard Ycz Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM&Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Yqk mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(Yui start z fin Last).
refine(Yg1j start tail z bs pl rows n bo arr tx log builder tab val M(reached_trans _ _ _ _ _ _ ToMerge E)ltac:(change(Ya3(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)ltac:(lia)ltac:(change(Yao(Yj tail)tx 32 tab);rewrite EqTail;exact Slot32)ltac:(change(Yl(Yj tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(Yui start(Yj mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End QbPo.
Module QbPp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM QbPN QbPP Qj9 QGh QcX QbPQ QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPR QbPE QbPS QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1l input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ya3 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Opt)as At.
apply(Yg1L start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yg0y input ctxt s0 k entry _ before D Root(reached_trans _ _ _ _ _ _ Opt Visit))as(nib&Now&Initial).
exact(Yg1N input ctxt s0 k before last nib v D(reached_trans _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End QbPp.
Module QbPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QC3 QbB QaD QaS Qag QtL Qgr Qda QJ Qoq Qfn Qg6 Qanu Qao5.
Theorem Yg1m {F} root(start owner s t:state 64 F)ret:mapped s ->reached root start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) -> (forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->lookup_code(code s)(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,rt)) ->reached root start(Yh guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yjf owner z) ->Yjf owner t.
Proof.
intros Map Site Run Optional.
rewrite YwS in Site,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&At&Get&Next&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yui owner z b eq_refl Z)as B.
pose proof B as((hp&ws&lo&hi&bs&storage&Hp&Hi&_) &_).
destruct(YaE(If Yro YgN panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(Yui owner u t Exit).
destruct(Yq9 _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Ypr _(YsV(w2n hp))_(YbWF(w2n hp))YgN eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (YgN,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yap _ _(proj1 block_pointer_after_init) (YgN,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(Ycau b u hp Mb Hp Hi Call);lia).
apply(YdsU owner b u hp Hp D WS BS W B).
exact(Ydrv owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End QbPq.
Module QbPr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QN QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM QbPN QbPP Qj9 QGh QcX QbPQ QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPR QbPS QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QbPp QbPq.
Theorem Yg1n input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry(Yh guestFn_get_account)s ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ya3 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
apply(Yg1m withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yg1l input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(Yui start s en eq_refl Own))end.
Qed.
End QbPr.
Module QbPs.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaK Qau.
Open Scope N_scope.
Import QoL Qfk Qa8 Qat Qaa Qg6 QbPH QaT QbPI Qbl Qce Qcq Qae.
Import alignment.
Import QT Qg7 Qaa Qat Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbC Qcy QaE Qit QbPS.
Theorem Yg1o {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya3 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n log ->Yn s hp ->Yn t next ->w2n hp<=w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->Yyo s t hp log ->Yjf start s ->Yjf start t.
Proof.
intros(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Log Hp Next Span D Byte W B Journal((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&WsEnd&Ws&_&Bg&Fit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in Bg;injection Bg as<-. unfold Yn in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as<-;injection Old as<-;injection H as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaJ]) ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybq s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y6H s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya9 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaJ index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yg17 row a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros row In a(b&len&Seg&Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_&Apart).
pose proof(Apart log YP b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YC in Cell;unfold YU in Dis;lia. }
apply(Yg1A start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(Yg1M s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(Yg1M s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QbPs.
Module QbPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT Qa0 QaP QaZT QbO QaZU Qa8 Qau QEK QdQ QhD Qit Qaak Qaal QkY Qac QDH Qcq QavG QbPs QbPM Qao5 Qg6 QbC.
Theorem Yg1p {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0w(Yh guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y4X s en).
{ intros k Mem;rewrite G;cbn[YxH List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2x s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDZ s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg1o start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_&_&_&_&_&_&Room&_).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(Yui start fin t Frame).
exact(Yg1H start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve ltac:(change(w2n key+20<=dimword 64);lia)(Yyv(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End QbPt.
Module QbPu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 QaT Qbl Qce.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM Qax QSv QDH Qaar Qbc QbB QhJ QaY QaD.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:Yd3E P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YFd TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yj t=Yj s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAB(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd3K s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YaE(YFd TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Ykd _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma Yg1q s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaE(YAB(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&ClearRun&Rest).
destruct(Yd3J s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ ClearRun);exact A).
destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(frame z t(Ykd _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem Yg1r s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Write);exact A).
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Ykd _ _ _ _ End)).
destruct(Yq9 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3J b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(frame fin z Exit(Yg1q en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QbPu.
Module QbPv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QZ QaT QaP QaZT QbO QaZU Qa8 Qau QEK QdQ QhD Qit Qaak Qaal QDH Qaar QaA Qcq Qao5 Qg6 QbPt Qaaq QbOl QbPu QDn Q1F Qab Qant Qas.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w/\group s/\Yjf start s.
Local Lemma stable:Yd3E P.
Proof.
intros s t Mem G D B(St&Gr&Live&O);split;[exact(Yd3F bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(Ydrr start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(YdsT s t);try now rewrite G.
+intros bs off tab _ _(Dom&Field);split;[now rewrite<-D|unfold Yl in*;now rewrite Mem in Field].
+exact O.
Qed.
Local Lemma put s t e1 e2 key val:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->evaluate(YFd TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St&Gr&Own)E1 E2 Run.
split;[exact(Yd3I s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(Yfzx s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_&_&_&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
assert(Dst:eval s(YFe TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YDf;[exact Ts|exact Wr]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFe TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with|- Yjf _ ?fin=>fin end in exact(Yui start z fin eq_refl(Yg1p start en z bo arr idx w key val rv pl rows n builder M(Yd3F bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(Yui start s en eq_refl Own)))end.
Qed.
Theorem Yg1s s t key val ret:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->withdrawal_tables s bo arr idx w ->group s ->Yjf start s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Yjf start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YRv u z rv Mu(Yd3D _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(stable u z Mem G D B H). }
exact(proj2(proj2(Yg1r P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End QbPv.
Module QbPw.
Import QY Qas.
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
Import Qagc Qbc QaD QT Qaan QU QQ Qac QJ Qab Qfn Qbk QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagd QbOw QXV QbOj QhD QEK Qai QG Qcb Qah Qit QSv QDH QaN QhJ.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPr QbOx QbPv Qao5 Qanu Qg6.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1t input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry credit_body s ->let layout:=ActiveLayout pl rows count builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd36,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(reached_trans _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(reached_trans _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yg1n input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(reached_trans _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(Yui start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6V&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaE Y00 YXS b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdU0 b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YXS u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUH _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxN st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YxN mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd38 st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTy b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YxH List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YE8];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybm _ _ _ _ StoreRun))as Lmid.
destruct(YaE(YAB(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3K mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
assert(Rb:Yjf start b)by exact(Yui start z b eq_refl Rz).
destruct Fm as(Gl&Older);assert(Hn:Yn mid(Yab hp(n2w 56)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:Yjf start mid).
{ apply(YdsU start b mid hp H Dom Ws Bs0 Older Rb).
exact(Ydrv start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(Yui start f t(eq_trans End(eq_trans Finish(eq_trans(Ykd _ _ _ _ R)Exit)))).
exact(Yg1s start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(Yui start mid en Entry Rmid)K Val Ev).
Qed.
End QbPw.
Module QbPx.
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
Import QT QU Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QXV QbOj QEK Qai QG Qaf Qcb QaA Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOx QbOy QhE QaM QaIk QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QbPw Qao5 Qg6 QYU.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1u input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdraw_credit_call s ->let layout:=ActiveLayout pl envrows n builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgU rows(n2w j)44) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(withdraw_credit_call,s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent Site)))).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybg s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAB;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- Yjf _ ?fin=>apply(Yui start z fin eq_refl)end.
exact(Yg1t input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(Yui start s en eq_refl Own)).
Qed.
End QbPx.
Module QbPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QaP Qae Qc7 Qab QiP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qanu.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qanv Qany QcF Qanw Qanx Qanz Qao6 Qg6 Qao5.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Definition Yg1v f:=bool_decide(f=strlit "create_ether" \/f=strlit "incorporate_tx_into_block").
Local Definition allowed f:=bool_decide(f=strlit "state_fresh_tx") ||returning_frame_reader 8 f||Yg1v f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Lemma Yg1w {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->Yjf start s ->Yjf start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp&ws&lo&hi&bs&storage&Ptr&Bound&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact(conj Live Order).
lazymatch goal with|- Yjf _ ?fin=>apply(YdsU start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);apply(Ydrv start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all:try(unfold Yn in*;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(intros;reflexivity).
all:match goal with|- ?G=>idtac G end.
Qed.
End QbPy.
Module QbPz.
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
Import QT QU QQ Qac QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QXV QbOj QEK Qai QG Qcb Qah QZ Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOx QbOy Qask QhE Qkd QaZ QaM QaIk QY QYU QbPx QbPy Qg6 Qant Qao5.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1x input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdrawal_iteration s ->let layout:=ActiveLayout pl envrows count builder in(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(withdrawal_iteration,s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YvR _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuY s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YvR _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YQs)=_=>set(b:=YQs)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent A2)))).
destruct(Ye6X _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya2 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(YgU rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:Yjf start en).
{ destruct(Yui start s b eq_refl Own)as(Lb&Ob);split.
- apply(Ydrr start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(YdsT b en);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-Dom|unfold Yl in*;now rewrite Mem in V].
+exact Ob. }
pose proof(Yg1u input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya2 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Yg1w start mid after _ _ Clear Mid)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply(Yui start z);[reflexivity|]. exact(Yui start last _ Exit(Yui start after last F Cl)).
Qed.
End QbPz.
Module QbQ0.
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
Import QT QU QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QXV QbOj QEK Qai QG Qcb Qit QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOx QbOy Qdx QaM QaIk QdO QY QYU QbPz Qao5 Qg6.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1y input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(reached_trans _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(Yg1x input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(Yui start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(Yhy(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(Yhy(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(Yhy(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End QbQ0.
Module QbQ1.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QEK QVL QVv.
Open Scope N_scope.
Theorem Yg1z input ctxt s0 k entry p s bo arr idx w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->reached(Yh guestFn_process_withdrawals)entry p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y9m s bo arr idx w Tables(YMG input ctxt s0 k entry p s D Root Site))as(Key&Above&_).
rewrite<-Key in Above.
destruct Tables as(hp&a&d&e&_&_&_&_&_&_&_&_&_&Ahead&_);lia.
Qed.
End QbQ1.
Module QZ6.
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
Import QG QN QT QJ QQ Qac QaT Qc4 QaA QpK Qab Qan QeS Qar Qai Qci QiP.
Import words.
Import QN QT QJ QG QQ QaT Qab Qh7 QeS QaYM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcH Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcB s limit ->YcB t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqh s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qao6 Qao5 Qg6.
Theorem Yg20 {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:YZ s).
{ refine(Yli fresh_tx_site start s Qc4.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with|- Yjf _ ?fin=>exact(Yui start z fin eq_refl(YdsX start en z v Ms Arenas Exec(Yui start s en eq_refl Own)))end end.
Qed.
End QZ6.
Module QbQ2.
Import QVv QVL.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 QjO Qc4 Qai Qa7 Qaf QG Qaw Qs8 Qaa QcJ Qez QaT QaP QaZT QbO QaZU Qa8 Qau QEK QdQ Qag QhD Qit Qaak Qaal Qaap QZ QDH QaY QSv Qaaq QhJ QY QpK.
Import SourceSemantics.
Import Ql1 Qasb Qcb Qah.
Local Opaque guestAst Yi.
Import Qasc QGR Qbe QaD Qrl.
Import QaD QhJ Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasg Qash Qasi Qasj QaIk QaM.
Import alist.
Import Qask Qasl QaZ QYE QdO Qun QjO QeS Qfz QSB QZA QZk QYU QXV QV2 QeD QbOj.
Import QIT QhY Qas.
Import QKM QoN QZl QYL QdB QeN Qeu QjQ QOZ Qay QbPo QbQ0 QbQ1 QZ6 Qao5 Qg6 QbPE.
Theorem Yg21 input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_withdrawals)s ->YFw s bo arr idx ->withdrawal_inputs s pl rows n bs ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->YIA s bs pl rows n bo arr ->YcW s hp directory parts records zones ->Y5d s hp bs parts records zones ->Yw3 directory records zones floor ->w2n arr+128<=floor<=w2n hp ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n(YD bs)+64<=w2n arr+128 ->YcL parts records zones bs 80 ->YcL parts records zones cell 8 ->YcL parts records zones keybuf 64 ->YcL parts records zones(YD bs)52 ->Yjf start s ->Yjf start t.
Proof.
intros D start Out Site O(Pl&Bs&Low&Plend&Rlow&Rend&Rslot&Nslot)U P Run Wcell InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
destruct(YaE Qc4.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp&ws&lo&hi&base0&storage&Old&Layout) &Ord).
pose proof Layout as(_&_&Above&BefWs&_&Ws&Registry&Base0&_&_&Storage&_).
rewrite Wcell in Ws;injection Ws as<-. rewrite Bs in Base0;injection Base0 as<-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd&_).
assert(Front:w2n YG<=w2n cell)by lia.
pose proof(Yg20 start s mid M Base Fresh U P New Own)as NewReplay.
destruct(Yg0M start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&Sk&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pl).
assert(At:reached(Yh guestFn_process_withdrawals)s(match Yh guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfF(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached(Yh guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBR mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(We:Yg03 suffix stop en bo arr idx w).
{ apply(Yg0K suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaE withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite<-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YeDu start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YFf mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeBe mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg09 b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7o bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(Complete:Yg09 en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0X bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yh guestFn_process_withdrawals)s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)Ybv=Some(ValWord keybuf))by(rewrite(YeAk s en _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4W en w suffix stop Source)as(pins&Offsets&Pin).
destruct(Yg0y input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite)as(nib&Nib&Nib0).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Nib0).
pose proof(Yg1z input ctxt s0 k s _ b bo arr idx w D(reached_trans _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:Yjf start en).
{ refine(Yg1y input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(Yui start mid b eq_refl NewReplay)).
- now rewrite<-Eq.
- unfold b;apply YaT. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YD(w_bs w))).
{ destruct(Y9m en bo arr idx w(proj1 We) (YMG input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(_&K&_);exact K. }
pose proof(Yg1k input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor D(reached_trans _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(Yui start x);[reflexivity|].
exact(Yui start fin x(Ykd _ _ _ _ Done)After).
Qed.
End QbQ2.
Module QbQ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf Qaq SiteTracker QaP Qc7 Qab QiP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qanv Qany QcF Qanw Qanz Qao6 Qbw.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Import QU QaW QdV Qrg Qab.
Import extra.
Import finite_map.
Example withdrawal_unique_call:YeM(QdV.invokes_name(strlit "process_withdrawals"))QG.entry_call=[YiM].
Proof. vm_compute;reflexivity. Qed.
Theorem Yg22 {F}(start caller:state 64 F)site args body ls rt pl:code start=Yi ->reached QG.entry_call start site caller ->YN site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->Ya caller(strlit "pl")pl ->site=YiM/\args=[Var Local(strlit "pl")] /\body=Yh guestFn_process_withdrawals/\ Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:QdV.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_& <-). destruct Enter as(vs&Args&Found&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
rewrite(YJ _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Found)as(m&E&Arg& ->);injection E as<-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End QbQ3.
Module Qs2.
Import QcF QdB QlT Qq7 QeS QaP.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QQ QG Qai Qaw Qrg QY Qah Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QSB Qfz QEK.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QvC QYZ QUG QbQ2 Qao5 Qg6.
Import QbQ3 Qpg QdP Qb8 Qaq SiteTracker.
Definition YXl f:=Y58 f&&negb(bool_decide(f=strlit "process_withdrawals")).
Theorem Yg23 input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YaO b -> (forall s ws,lreach YaO b YiM s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yjf start s ->YeYK s ws) ->YlE YaO b(Yjf start)YXl ->YlE YaO b(Yjf start)Y58.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YXl;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Here))as At.
assert(Is:site=YiM).
{ assert(Hit:QdV.invokes_name(strlit "process_withdrawals")site=true)by(destruct site;cbn[YN]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaW.Yc3 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(Yui start(Yj caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper&cell&lo&hi&base&row&Old&Layout) &_).
pose proof Layout as(_&_&_&_&_&Ws&_).
destruct(Supply caller cell Here Ws Pre)as(bo&arr&idx&pl&rows&n&bs&Journal& (Pl&Fields) &Index&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
destruct(Yg22 start caller YiM args body ls rt pl(proj1 M)At Calls Enter Pl)as(_&Args& -> &Arg).
destruct(YS7 YeYJ YiM start caller 0 withdrawal_after_block_record M(Yac _ _ _ D)U P At(N.le_0_l _))as(b0&out&_&Out&_&CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(YbD _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:Qfz.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yj en=Yj caller)by(reflexivity).
pose proof(YuU caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp).
{ pose proof Fields as(_&PlBase&PlEnd&_).
pose proof(proj1 Block)as(base1&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_&_&Top).
lia. }
pose proof(YeAA caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(YeA9 caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(Yui start z(Yj z)eq_refl).
exact(Yg21 input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg(Yui start caller en Same Pre)).
Qed.
End Qs2.
Module QbQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf SiteTracker Qab Qb8 Qrg QdG QdW QeW QeL Qey Qbk Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRg:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yg24 {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s YiM caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiM caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yf2 withdraw_name a s YiM caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Definition Yg25 {F} root(start s t:state 64 F):=exists en z v,reached root start sysbody en/\Yj en=Yj s/\ evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yj t=Yj z.
Lemma Yg26 {F} root(start s caller:state 64 F)args tail:let site:=Seq(panLang.Call(Some(None,None))YcRg args)tail in code start=Yi ->reached root start site s ->lreach site s YiM caller ->exists t,evaluate(panLang.Call(Some(None,None))YcRg args,s)=(None,t) /\Yg25 root start s t/\ locals t=locals s/\reached root start tail t/\lreach tail t YiM caller.
Proof.
intros site C At Path.
destruct(Yg24 s caller(panLang.Call(Some(None,None))YcRg args)tail eq_refl Path)as(t&Run&Rest).
destruct(Ydi s t None YcRg args Run)as(body&ls&rt&v&z&Enter&Eval&Exit&Loc).
assert(Fn:FLOOKUP Yi YcRg=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End QbQ4.
Module QbQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf SiteTracker QQ Qab Qb8 Qrg QdG QdW QeW QeL Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRg:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Import QcV QcZ QbQ4.
Theorem Yg27 {F}(start b caller:state 64 F):mapped start ->reached QG.entry_call start YaO b ->lreach YaO b YiM caller ->exists a h v,evaluate(YjV,b)=(None,a) /\Yg25 QG.entry_call start b a/\locals a=locals b/\ reached QG.entry_call start Yon a/\ reached QG.entry_call start Yju h/\ memory h=memory a/\globals h=globals a/\memaddrs h=memaddrs a/\be h=be a/\ FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\ evaluate(YgI,h)=(None,v) /\Yg25 QG.entry_call start h v/\locals v=locals h/\ reached QG.entry_call start YhV v/\lreach YhV v YiM caller.
Proof.
intros M Outer Path.
destruct(Yg26 QG.entry_call start b caller Yk7 Yon(proj1 M)Outer Path)as(a&Beacon&First&L&At&Rest).
destruct history_prefix_shape as(Shape&_&Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad&_)|(q&m&Edge&R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in*end.
destruct(Yg24 u caller YCp Yju eq_refl R)as(h&Hash&Later).
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&Byte&_).
pose proof(Ygp _(@YhH F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yju h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply Ytz;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yg26 QG.entry_call start h caller Yctv YhV(proj1 M)HAt Later)as(v&History&Second&Lv&Last&Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeN(strlit "pl")(YCp,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QbQ5.
Module QbQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcc QUG Qrg Qme QbY Qak QcV QU Qac QQ QG QN QT QJ Qai QeV QeB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qvs QeL Qey SiteTracker.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation operand:= ([Var Local(strlit "pl")]).
Lemma Yg28 {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s YiM caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiM caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yf2 withdraw_name a s YiM caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Lemma Yg29 {F}(s caller:state 64 F)bo arr pl rows n bs cell:mapped s ->lreach YfC s YiM caller ->Ya s(strlit "pl")pl ->YbT s bo arr pl rows n bs cell ->YeYK caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq YiM(Seq panLang.Skip request_site)).
destruct(Yg28 s caller YHO(Seq panLang.Skip wsite)eq_refl R)as(u&Run&Rest).
destruct(Yg28 u caller panLang.Skip wsite eq_refl Rest)as(v&Sk&Last);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad&_)|[Left|(post&Do&Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
apply(YeYL caller bo arr pl rows n bs cell).
+exact(eq_trans(YeN(strlit "pl")(YHO,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+exact(YeYM s caller bo arr pl rows n bs cell M Run State).
- pose proof(Yf2 withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.
Theorem Yg2A {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return v),last) ->YbT en bo arr pl rows n bs cell ->YbT last bo arr pl rows n bs cell) ->reached QG.entry_call start(Seq Yet YfC)entry ->lreach(Seq Yet YfC)entry YiM caller ->Ya entry(strlit "pl")pl ->YbT entry bo arr pl rows n bs cell ->YeYK caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(Yg28 entry caller Yet YfC eq_refl R)as(fin&Run&Tail).
assert(Loop:reached QG.entry_call start Yet entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start YfC fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(Yg29 fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeN(strlit "pl")(Yet,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(YeAN start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QbQ6.
Module QbQ7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qcc Qq7 QUG Qvs Qrg Qme QbY Qak QcV QU Qac QQ QG QN QT QJ Qai QeV QeB QdB Qab QdG QeW QdW Qc4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QbQ6 QCt QeL SiteTracker.
Theorem Yg2B {F}(start s caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return v),last) ->YbT en bo arr pl rows n bs cell ->YbT last bo arr pl rows n bs cell) ->reached QG.entry_call start YhV s ->lreach YhV s YiM caller ->Ya s(strlit "pl")pl ->YbT s bo arr pl rows n bs cell ->YeYK caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg28 s caller panLang.Skip _ eq_refl R)as(u&SkipRun&Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
assert(Root1:reached QG.entry_call start(Seq Qc4.fresh_tx_call(Seq YrC YwK))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(Yg28 s caller Qc4.fresh_tx_call(Seq YrC YwK)eq_refl Ru)as(v&Fresh&Rv).
assert(Root2:reached QG.entry_call start(Seq YrC YwK)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(YeAO start s v 0 bo arr pl rows n bs cell M B U P(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(Yg28 v caller YrC YwK eq_refl Rv)as(t&Anc&Rt).
assert(Root:reached QG.entry_call start YwK t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(YeYN v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in*.
pose proof(YeN(strlit "pl")(YrC,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeN(strlit "pl")(Qc4.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }
destruct(lreach_first _ _ _ _ Rt)as[(Bad&_)|(q&m&E&Next)];[discriminate Bad|].
change YwK with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)])) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yet YfC)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad&_)|(q&m&E2&Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yet YfC)entry)by(eapply reached_child;[eapply reached_child;[exact Root|apply Ytz;exact E]|apply Ytz;exact E2]).
assert(Loop:reached QG.entry_call start Yet entry)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(Yyf t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yg2A start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QbQ7.
Module QbQ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q5y Qcc QG Qb8 Qai1 Qcg QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 QaoJ.
Theorem Yg2C input ctxt s0 k b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbT b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeF7 input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yfo start b b'(proj1 M)At At')as<-.
destruct(Ydsy input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(Yfo start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ym4 input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YD bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yyf first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yl(Yj first)pl 48=Word rows/\Yl(Yj first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QbQ8.
Module QbQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QG QdW Qb8 QdG Qag QQ Qah QJ QN QT Qac Qab QU Qaw Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUG QbQ4 QbQ5 QbQ7 QbQ8 SiteTracker Qrg QeW QdG Qag Qoq QbY.
Import Qak Qav Qae.
Theorem Yg2D input ctxt s0 k b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->lreach YaO b YiM caller ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> (forall bo arr pl rows n bs cell t,evaluate(YjV,b)=(None,t) ->Yg25 YaO b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT b bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yju s ->evaluate(YgI,s)=(None,t) ->Yg25 QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yaf s ->evaluate(Yaf,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) ->forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YeYK caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(Yg27 start b caller M Outer Path)as(a&h&v&RunBeacon& (first&end1&rv&First&Frame1&Run1&Exit1) &L1&At&HAt&Mem&Gl&Dom&Byte&Pl0&RunHistory& (second&end2&ret&Second&Frame2&Run2&Exit2) &L2&Last&Visit).
destruct(Yg26 YaO b b caller Yk7 Yon(proj1 Mb)(reached_root _ _)Path)as(a' &LocalRun&Returned&_).
change(evaluate(YjV,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as<-.
pose proof Returned as(f&z&r&LocalFirst&_).
destruct(Yg2C input ctxt s0 k b f D Outer LocalFirst U P)as(bo&arr&pl&rows&n&bs&ws&Wb&Pl&Front&Before&Cb).
assert(Stable:keeps_key(strlit "ws")Ynv YaO=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Yaa _ _ _ _ Path))),Wb in Ws;injection Ws as<-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h0&key&log&owner&tab&Ha&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H,Ha;rewrite H in Ha,Alloc;injection Alloc as<-.
assert(Ch:YbT h bo arr pl rows n bs ws).
{ apply(YeAL a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H ltac:(unfold Yn;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yg2B start v caller bo arr pl rows n bs ws M(Yac _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in*;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QbQ9.
Module Quq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaP QJ SiteTracker QbY QG Qak QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 Qav Qaf QeL QT QaP QaM QahA QdP Qrg Qai QEK QeW QdG Qs2 QbQ9 QbQ8 QUG QbQ4 QdW Qag Qoq Qg6 Qpg Qcc Qak.
Definition Yg2E {F}(start b:state 64 F):= (forall bo arr pl rows n bs cell t,evaluate(YjV,b)=(None,t) ->Yg25 YaO b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT b bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yju s ->evaluate(YgI,s)=(None,t) ->Yg25 QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yaf s ->evaluate(Yaf,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell).
Definition Yg2F {F}(start:state 64 F):=forall b u,reached QG.entry_call start YaO b ->lreach YaO b YiM u ->exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YeYK u cell.
Theorem Yg2G input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> (forall b,reached QG.entry_call start YaO b ->Yg2E start b) ->Yg2F start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YJ _ _ C _ _ Outer)as Cb.
destruct(Yg26 YaO b b u Yk7 Yon Cb(reached_root _ _)Path)as(a&LocalRun& (f&z&r&First&_) &_).
destruct(Yg2C input ctxt s0 k b f D Outer First U P)as(bo&arr&pl&rows&n&bs&ws&Wb&_).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb(eq_refl:keeps_key(strlit "ws")Ynv YaO=true)(Yaa _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(Yg2D input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.
Theorem Yg2H input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YaO b ->Yg2F start ->YlE YaO b(Yjf start)YXl ->YlE YaO b(Yjf start)Y58.
Proof.
intros D start U P Outer Cats Other;apply(Yg23 input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell&Name' &Cat);rewrite Name in Name';now injection Name' as<-.
Qed.
End Quq.
Module QbQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe7 QlM Qak Qaq QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QRj Qa3 Qb4O QlW QgS QYY.
Import FrameIterationWork Qgp Qub Qgz Qd5 QHJ Qe7 QlM.
Lemma Yg2I {F}(origin s:state 64 F)ev rec site f args cost:YsM f=Some cost ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->forall p ls rt r z,YSd origin s ev rec/\Yei origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YSd origin z ev rec/\Yei origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live&Watch)Entry Body Good.
split;[exact(Yeqq origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe&Other);rewrite<-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(Ydz6 ev rec a Gap Observe)as Away.
pose proof Entry as(vs&Args&Look&_);set(en:=set_locals ls(dec_clock s))in*.
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHJ.YGu Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YDN en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFQ en z ev sp v Ev Read Body)as(_&_&Cells).
exact(Cells a(YUR ev a 16 Away Roof ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YQX en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(Yxl en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold Yaxv in Away;lia.
Qed.
End QbQA.
Module Q8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak QaU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QRj Qa3 Qb4O QlW QgS Qb4W QYY QmH.
Import QHJ.
Import QbQA Ql9 Qgz Qub QbW QYx QtN Qbu Qzq FrameIterationWork Qbq.
Lemma Yg2J {F}(s:state 64 F)ev rec f args cost p ls rt r z:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yvi s ev rec ->Yvi z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*;unfold YsM in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHJ.YGu Look)as ->.
exact(Ydz3 en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Words;left;rewrite Yo by lia;lia).
destruct Bank as(base&cap&top&B&C&T&Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.
Lemma Yg2K {F}(s t:state 64 F)ev rec(b:word 8):mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ybn s ev 16<YuL(w2w b) ->eval s Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Fetch Run;apply(Y7R s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=YaY s(w2w b))in*.
set(P:=fun x:state 64 F=>(YSd s x ev rec/\Yei s x ev rec) /\Yvi x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye1X s x y ev rec Eq Live)|]|exact(YdfK x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yeqp ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg2I s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg2J x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yl z rec i=Yl s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Y8;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yl z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yl z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q8V.
Module QCW.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFi QQ QT.
Open Scope N_scope.
Import QaG Qaj Q8V Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qar.
Definition Yg2L {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\Yss s b.
Lemma Yg2M {F}(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j -> ~YbH s t j ->YZ s ->Yg2L s ->YdO s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc&b&Pc&Fetch&child&Active&Short).
unfold YF in Active;rewrite(proj1(proj1 L))in Active;injection Active as<-.
destruct(YlZ s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yg2K(Ybj(YaX s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(Ysj s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
Definition YrZ {F}(s t:state 64 F)j:=YfTk s t j/\ (YbH s t j \/ ~Yg2L s).
End QCW.
Module Qmb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q1K QfG QZT QcF Qao QG QT QJ QZ Qab QF5 QxB Qaq QaH Qdg Qcs.
Open Scope N_scope.
Definition Yg2N {F}(en:state 64 F)msg addr:=forall te count,Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya1 en YcA entry ->forall site s f args b ls rt,reached YcA entry site s ->YN site f args ->Ybpg f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->Yft b(set_locals ls(dec_clock s))addr.
End Qmb.
Module QbQB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QZ Qao QQ Qf3 Qa6 QaG.
Open Scope N_scope.
Import Qgz Qub Qbb Qa3.
Import asm.
Import extra.
Import Q9i Qard QJ Qac.
Import QbDC QBj Qdu QbD ProtectedGlobal Qaq Qaj.
Import QGa Qfn QeA QzB Qa3 QbD9 Qab QgH QaD QaA Qb9.
Lemma Yg2O {F} root(start origin s t:state 64 F)ev rec key q rv:let node:=DecCall key quad(strlit "stack_pop")[]q in mapped start ->YH ev ->w2n rec+104<=w2n ev ->reached root start node s ->YjC origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->exists x z,reached root start q x/\YjC origin x ev rec/\spendable x ev=spendable s ev/\ evaluate(q,x)=(Some(panSem.Return rv),z) /\Yj t=Yj z.
Proof.
intros node M Fr Gap At Live E.
destruct(Yff root start s t _ _ _ _ _ rv At E)as(vs&p&ls&rt&val&mid&last&A&Look&_&Run&Visit&Tail&End&_).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(Yaod _ _ _ _ _ _ _ _ E)]]).
assert(Here:YN node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(YfMJ root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YfJu root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_&Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YDJ origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yg2P f:=YdB(map strlit["stack_pop";"pc_add"])f.
Import QbDN.
Lemma Yg2Q wide:Yjp(YfMV wide)Yg2P(YfMY wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QTd.
Lemma Yg2R {F} wide(origin s x t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMB wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached(YfMU wide)s(YfMY wide)x ->YjC origin x ev rec ->evaluate((YfMY wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>YjC origin y ev rec/\spendable y ev=spendable x ev).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B&A);split;[exact(YDJ origin u v ev rec D B)|].
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yg2P f=true ->YN site f args ->YcR(YfMU wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B&Bal)Enter Run Good.
assert(S:YfMH f=true)by(apply Ym0 in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:YAl f=true)by(apply Ym0 in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(YfMJ(YfMU wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YfJu(YfMU wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(YfMV wide)q=true ->Yej(YfMU wide)s P q).
{ intros q Mark u r v Hit(B&Bal)Step Good.
destruct(YfMc wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K&G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(YBB(YfMU wide)s P T Yg2P Helpers M(YfMV wide)W(YfMY wide) (Yg2Q wide)x _ t At(conj Live eq_refl)E I)).
Qed.
Import Qb1Z.
Local Opaque evaluate Yi guestAst.
Lemma Yg2S {F}(s:state 64 F) (base:word 64)args p ls rt:mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(YegP s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base[(strlit "start",quad);(strlit "size",quad)]One(Yh guestFn_charge_with_memory)One p ls rt(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.
Theorem Yg2T {F} wide(s t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjC s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMB wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate((YfMU wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite YfMb in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(Yg2O(YfMU wide)s s s t ev rec(strlit "start")(YfMa wide)rv M Fr Gap ltac:(rewrite<-YfMb;apply reached_root)Live FirstRun)as(x&z&At1&L1&Bal1&End1&Z1).
destruct(Yg2O(YfMU wide)s s x z ev rec(strlit "value")(YfMZ wide)rv M Fr Gap At1 L1 End1)as(y&u&At2&L2&Bal2&End2&Z2).
unfold YfMZ in End2,At2.
destruct(YaE(YfMX wide) (YfMY wide)y u rv eq_refl End2)as(after&Charge&End).
assert(Visit:reached(YfMU wide)s(YfMY wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfMX in Charge.
destruct(YbM _ _ _ _ _ Charge I)as(vs&pc&ls&rt&val&mid&A&Look&Exec&_& ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in*end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply YerG;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(YfMG s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(Yg2R wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit(YDJ s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YfL8 y argv pc ls rt My Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply Yg2S;[exact My|exact Enter]).
rewrite Three in Base;injection Base as<-.
destruct L2 as(B&Buf&Arena).
pose proof(proj1(YfL3(set_locals ls(dec_clock y))mid val ev rec(n2w 3)a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yj t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QbQB.
Module QbQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbT Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QRI QfD QuN Qf3 Qwz QbQB QGa QGv QTd.
Theorem Yg2U {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y8k wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjC s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMB wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Ys0 s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=YaY(Ybj(YaX s)pc)(w2w b))in Body.
assert(Route:exists cost,Yge(w2w b:word 64)dispatcher=Some(cost,Some(Ykk(YfMe wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YfMf. }
destruct Route as(cost&R);destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfMg wide)as Fn.
destruct(YaT6 _ _ en z rv(proj1 M) (Yxw _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Yg2T wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yj t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qa3.Ybn,Yl;rewrite Mem;exact Debit.
Qed.
Theorem Yg2V {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y8k wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjC s s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->Ys0 s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yg2U wide s t b price ev rec cur gas);eauto;now left. Qed.
End QbQC.
Module QbQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbK Qaz Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbJ Qcp QbT Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qci Qbq QG Qaw QaR Qah Qa4.
Import SourceSemantics.
Import Qkt Qa4 QkL Qci Qex QAk QgI QVQ Qih Qb7 QcE QbED Qy2 Q4N QlF QbJ Qvt Q2D QbE QFi QkE QbQC QGv Qem.
Theorem Yg2W wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOd start ->Yg7 start ->reached QG.entry_call start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ys0(dec_clock s)t e ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->YfTd wide(dec_clock s) ->YAn d s=Some n ->exists depth,YcCJ depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(YfE8 _ _(YfSt input ctxt s0 k D Banks Sites s At On Tick))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(Yf6 start M0(Yac _ _ _ D)(Yf7 _(proj1 M0)Sites))as(U&P).
pose proof(Ymi start s Yb8 0 M0(Yac _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YfTg wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YDa(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr&Pc0&B0).
set(byte:=(n2w(Y8k wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(Y8k wide))by(destruct wide;reflexivity).
rewrite<-ByteCast in B0.
assert(Em:empty_word s)by exact(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3B(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCq(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YgW(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=Y8k wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0&Al&Checked).
destruct(YfTf wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur&gas&Len&Gas&Cap&Align&Roof).
pose proof(Yg2U wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold Y3B;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSv(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSy(Ybj(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YgW(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+unfold Y3B;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfTU(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfTS(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem Yg2X wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOd start ->Yg7 start ->reached QG.entry_call start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ys0(dec_clock s)t e ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->YfTc wide(dec_clock s) ->YAn d s=Some n ->exists depth,YcCJ depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yg2W wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC(YfTe wide(dec_clock s)Mem)).
Qed.
Theorem Yg2Y wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOd start ->Yg7 start ->reached QG.entry_call start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ys0(dec_clock s)t e ->source_work YE YR(dec_clock s)=Some j -> ~YbH(dec_clock s)t j ->YfTb wide(dec_clock s) -> (forall ev,YF s ev ->Yae s ev/\YdK s ev) ->YAn d s=Some n ->n<=200000001 ->exists depth,YcCJ depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(Yg2X wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(Ye2U s ev d n Active Align Input Limit)).
Qed.
End QbQD.
Module QbQE.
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
Import QT Qab Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QIK QJ QQ Qih QRC Qa61 QGj Qyj QVQ QDS QbN.
Definition Yg2Z {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->Yayz s) /\ (forall s t b,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->YayC b=true ->Yayn(dec_clock s)t b ->Yaz0(Yj s)) /\ (forall s t e n,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t e ->Yayv e ->Ye5 s n ->n<=credit ->exists m,Ye5 t m/\m<n).
Lemma Yg2a {F} root(start:state 64 F)credit:Yg2Z root start credit ->Ye2W root start credit.
Proof.
intros(Basic&Rejected&Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(Qaz.YaC YE YR(dec_clock s))as(j&W).
destruct(YDa(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(Yayo(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b&k&Returned)|(b&k&h&Failed&Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|Rest].
+exact(Yayl s t b k n(proj1 M)Known(Yaz2 s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(YayE(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(YayC b)eqn:B.
+apply(Yayu(dec_clock s)t b n(proj1 M) (Yaz3(Yj s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
*exact(YK9 s(dec_clock s)n eq_refl eq_refl Pot).
*exact B.
*exact Path.
+exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QbQE.
Module QtP.
Import Base.
Import Qev.
Open Scope N_scope.
Import Qb1.
Definition Yg2b:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.
Theorem Yg2c:Ydff YWw=Some Yg2b.
Proof. vm_compute;reflexivity. Qed.
End QtP.
Module Q4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaz Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import Qkt Qa4 QbN Qex Qih QbE QFi Qem QmJ.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import QN QT Qab Qbd Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QIK QJ QQ Qih Qa61 Qyj QbN.
Definition Yg2d {F}(s t:state 64 F):=exists wide j,source_work YE YR(dec_clock s)=Some j/\~YbH(dec_clock s)t j/\ YfTb wide(dec_clock s) /\forall ev,YF s ev ->Yae s ev/\YdK s ev.
Definition Yg2e {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->Yayz s) /\ (forall s t b,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->YayC b=true ->Yayn(dec_clock s)t b ->Yaz0(Yj s)) /\ (forall s t e n,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t e ->Yayv e ->Ye5 s n ->n<=credit ->~Yg2d s t ->exists m,Ye5 t m/\m<n).
End Q4a.
Module QbQF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe9 QN QT Qq6 QrP FrameIterationWork Qex QGv Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG Qbu Qa3.
Definition Yg2f {F} (s:state 64 F)(b:word 8):=exists ev wide a c d h,YF s ev/\w2n b=Y8k wide/\ fst(evaluate(Yh guestFn_stack_pop,Yj s))=Some(panSem.Return(Yjv a c d h)) /\ w2n(Y8(memory s)ev 32)<w2n(Yhx a c d h)+(if wide then 32 else 1) /\ wide=true/\ dimword 64+w2n(Y8(memory s)ev 40)<w2n(Yhx a c d h)+32.
Import QJ Qex QaH Qa4 FrameIterationWork.
End QbQF.
Module QbQG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qa4.
Import SourceSemantics.
Import Qkt Qa4 QkL Qex QAk QgI Qih Qb7 QFi QkE Qem QbQD QbQE QmJ.
Import Submission.
Import Challenge NatE SubmissionModel.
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
Import QN QT Qab Qbd.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ QQ Qih Qyj Qbu Q4a QkE QFi QZ.
Definition Yg2g {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t e ->Yayv e ->Ye5 s n ->200000001<n<=credit ->Yg2d s t -> (exists ev,YF s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615) ->exists m,Ye5 t m/\m<n.
Theorem Yg2h input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOd start ->Yg7 start ->Yg2e QG.entry_call start credit ->Yg2g QG.entry_call start credit ->Yg2Z QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic&Rejected&Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Yg2d s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(Y0r s n)Pot)as(d&Read).
pose proof Aligned as(wide&j&Work&NC&Fetch&Placed).
destruct(classic(exists ev,YF s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+destruct(Yg2Y wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth&Check).
unfold YcCJ in Check;destruct(YAn depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y0r;exists depth;exact Next|now apply N.ltb_lt].
+exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:YfTc wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf&len&Len&Align);split;[exact Buf|].
unfold YMg;apply andb_true_iff;split.
- apply N.eqb_eq;unfold Y8,Yl in*;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(Y8(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(Y8(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(Y8(memory s)ev 64));change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yg2X wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth&Check).
unfold YcCJ in Check;destruct(YAn depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply Y0r;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End QbQG.
Module QbQH.
Import Qx2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qci QAk Q87 Qex QxS Qa3 Qih Qa4 FrameIterationWork Qbm Qar Qar0 QbJ Qx4 QQ Qah Qaw QJ QN QT Qab Qbq QaR QbK QaH QaJs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb7 QcE Qbz Qxn QbED QkL QPj Q4a.
Definition Yg2i {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t e ->YQL e ->YQZ e=false ->YQB e=false ->Ye5 s n ->n<=credit ->~Yg2d s t ->exists m,Ye5 t m/\m<n.
Theorem Yg2j input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YOd start ->Yg7 start ->Yg2i QG.entry_call start credit ->Yg2e QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yf6 start M0(Yac _ _ _ D)(Yf7 _(proj1 M0)Sites))as(U&P).
assert(Fields:forall s,reached QG.entry_call start Yb8 s ->YmC s ->clock s<>0 ->Yaz4 s/\Ybtb s/\YZ s/\empty_word s).
{ intros s Hit On Tick.
destruct(YfSt input ctxt s0 k D Banks Sites s Hit On Tick)as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
assert(Head:YdzD s)by(exists ev,rec,tail,root,stack;auto).
pose proof(Ymi start s Yb8 0 M0(Yac _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(YeV input ctxt s0 k QG.entry_call Yb8 s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(YcCI s child r older Ch)as(d&I);apply YcC9.
exact(proj1(YdzE s d child r older Head I)).
- intros child r older Ch;destruct(YcCI s child r older Ch)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Ord);apply(YcCD s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(YdzE s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yaz6 ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo&_&_&Empty).
apply(Yaz7(Yj s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Ytd(Yj s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo&Ops&Arena&Empty).
refine(YdzC s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End QbQH.
Module QbQI.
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
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qcs Qaq QhQ Qdu Qao.
Import asm.
Import panLang.
Import Q7o.
Import Parameters.
Import QrL Qah Qaw.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QCp QaMm QyI QaMl QaMs QaMj.
Local Opaque guestAst Yi evaluate.
Definition Yg2k(p:prog 64)f:=YcOm f||bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcOR).
Example decoder_writer_sites:site_writer_check YcOk(fun _ _=>false)Yg2k decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yg2l input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr -> (forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YN q g xs ->List.In g YcOb ->QJ.entry_call u g xs body loc sh ->Yft body(set_locals loc(dec_clock u))addr) ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YbRj YcOk(fun _ _=>false)Yg2k decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yg2k in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+unfold YcOm in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs&_&Lu&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ en C _ _ Visit)Fn Lu)as ->.
apply(YbRj(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yh guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YcOh start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YcOk in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+apply existsb_exists in Fixed as(i&Inside&Eq);apply bool_decide_spec in Eq;subst a.
destruct(YcOy start s u site args _ ls rt i e v(proj1 M) (YYt input ctxt s0 k D)At Here Enter Visit Val)as(w& ->).
exact(YcOi _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(Yaej e u v Scalar Val)as(w& ->);split;[|exact Logic.I].
pose proof(YcPR start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End QbQI.
Module QbQJ.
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
Import Qb9 Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak Qcs Qaq QhQ Qdu Qao Qlo Qav.
Import asm.
Import panLang.
Import Parameters.
Import QEB QY.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QCp QaMl QaMj QcF QbQI Qcf Qlo Qb9.
Local Opaque guestAst Yi evaluate.
Definition Yg2m:=Eval vm_compute in List.filter Y29(subs(Yh guestFn__rlp_validate_items_body)++subs(Yh guestFn_rlp_list_to_slices)).
Definition Yg2n(q:prog 64):=match q with|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Yg2m) |StoreByte _ _=>true|_=>false end.
Definition Yg2o:=Eval vm_compute in grow_preparation 12 YcOb.
Definition Yg2p:=YdB Yg2o.
Example rlp_writers_closed:forallb(YaF Yg2n Yg2p)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma Yg2q g:List.In g YcOb ->Yg2p g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Yg2r {F}(en:state 64 F)addr:=forall a e u dst v,List.In(Store a e)Yg2m ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yg2s input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yg2r(set_locals ls(dec_clock s))addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yg2l input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ start Cs _ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in*;pose proof(YJ _ en C _ _ Visit)as Cu.
pose proof(YeP _ _ rlp_writers_closed u g xs body loc sh Cu Entry(Yg2q g In))as Checked.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaU _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[Yg2n]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p&Ip&Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(reached_trans _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaU _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QbQJ.
Module QbQK.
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
Import Qb9 Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import Qcs QhQ Qdu Qao QaN Qlo.
Import asm.
Import panLang.
Import Parameters.
Import QrL QEB.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QCp QaMl QcF QbQI Qcf Qlo Qb9.
Local Opaque guestAst Yi evaluate.
Import QbQJ Qbg QbEc QMF QMd Qa0O QaN.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yg2t {F}(en:state 64 F)addr:code en=Yi ->YdKl push_locals en ->YdKe en addr ->Yft Y7d en addr.
Proof.
intros C Loc Room;unfold Y7d.
apply(YfUm en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition Yg2u:=Eval vm_compute in List.filter Y29(subs Ya8V).
Definition Yg2v(q:prog 64):=match q with Store a(Var Local k)=>match Yzx(strlit "rec")a with Some _=>YdB(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Yg2w(q:prog 64):=match q with DecCall k One f[Const n]_=>bool_decide(k=strlit "rec") &&bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition Yg2x:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition Yg2y:=YdB Yg2x.
Example parser_push_cut:forallb(cut_entry Yg2w Yg2v Yg2y)(functions guestAst)=true/\ Yfu Yg2w Yg2v Yg2y decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaW.
Example push_bindings:YeM Yg2w decoder_body=[Y7d].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yg2v Yg2u=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yg2z:=Eval vm_compute in List.filter Y29(subs(Yh guestFn_rlp_list_to_slices)).
Example parser_store_partition:Yg2m=Yg2u++Yg2z.
Proof. reflexivity. Qed.
Theorem Yg30 {F}(en:state 64 F)addr:code en=Yi -> (forall x,reached decoder_body en Y7d x ->YdKl push_locals x/\YdKe x addr) -> (forall a e u dst v,List.In(Store a e)Yg2z ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->Yg2r en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:Yfu Yg2w Yg2v Yg2y(Store a e)=false).
{ cbn[Yfu Yg2w];assert(W:Yg2v(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yfz _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q&x&K&At&R).
pose proof(Yc3 Yg2w _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh&Room).
exact(proj1(Yg2t x addr(YJ _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QbQK.
Module QbQL.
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
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import Qcs QhQ Qdu Qao QaO.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QCp QaMl QcF QbQI.
Local Opaque guestAst Yi evaluate.
Import QbQJ QbEc QMF QMd Qa0O.
Import alist.
Import QbQK Qr0 Qs0 QaO SiteTracker QJt QaW.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma Yg31 {F}(s:state 64 F)x sh v:YdKl push_locals s ->push_shape x sh=true ->shape_of v=sh ->YdKl push_locals(set_var x v s).
Proof.
intros P Ty<- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as<-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma Yg32 {F} p(s t:state 64 F)r:shape_checked p=true ->YdKl push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YdKl push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YbFw x p Check s t r Run Ok)as Same;unfold YKo in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yg33 {F} p(s u:state 64 F)q:shape_checked p=true ->decls_good push_shape p=true ->YdKl push_locals s ->lreach p s q u ->YdKl push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true/\decls_good push_shape q=true/\YdKl push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C&G&Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply Yg31;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(Yg32 _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(Yg32 _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(Yg31(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition Yg34(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg2w(fst(snd(snd d)))with[]=>true|_=>YcMN push_shape d&&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb Yg34(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem Yg35 {F}(en x:state 64 F):code en=Yi ->reached decoder_body en Y7d x ->YdKl push_locals x.
Proof.
intros C Hit;destruct(YPj _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ Yg2w Inside eq_refl)as Bad;change(List.In Y7d[])in Bad;contradiction.
- pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ Yg2w Inside eq_refl)as Mark.
pose proof(YJ _ _ C _ _ At)as Cs.
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool eqn:OK in Look;[injection Look as<- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg34 in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg2w body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yg33 body _ x Y7d Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.
Definition Yg36 {F}(en:state 64 F)addr:= (forall x,reached decoder_body en Y7d x ->YdKe x addr) /\ (forall a e u dst v,List.In(Store a e)Yg2z ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yg37 {F}(en:state 64 F)addr:code en=Yi ->Yg36 en addr ->Yg2r en addr.
Proof.
intros C[Room Slices];apply(Yg30 en addr C);[|exact Slices].
intros x At;split;[exact(Yg35 en x C At)|exact(Room x At)].
Qed.
End QbQL.
Module QbQM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qad QO0 SiteTracker QJt QaW QQ QN QJ Qaf QY Qcs Qac Qr0 QJx Qxv QRt QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition Yg38(q:prog 64):=match q with|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&match e with|Var Local t=>bool_decide(t=strlit "total") |Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off") |_=>false end|_=>false end.
Definition Yg39(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg38(fst(snd(snd d)))with|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb Yg39(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3A input ctxt initial k root en u de dv dst v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)root en ->mapped en ->collect_sites Yg38 root=[] ->Yg38(Store de dv)=true ->reached root en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YPj _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YJ _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs&_&Look&_).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg39 in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg38 body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct YeTf as(rf&Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> &P&Len& ->).
pose proof(reached_child _ _ _ _ _ _ At(YeQA _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YeTh _ u 0 P Len de dv dst v Me ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(intros y shape0 argv tl st Within;destruct(Ydb3 input ctxt initial k y shape0 argv tl st Decls(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(Yaa _ _ _ _ Within))))as(hp&Ptr&_&Hi&_);exists hp;split;[exact Ptr|split;[lia|exact Hi]])Inside D V)as(_&Below&Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yy)with scratchStart in Below;lia].
Qed.
End QbQM.
Module QbQN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Ql7 QYC QcQ Qdg Qav QkC QiP.
Open Scope N_scope.
Import QYX Qa0O.
Definition Yg3B(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:forallb(YaF Yg3B YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3C {F}(en st:state 64 F)cap:code en=Yi ->Yeq cap(globals en) ->reached Ya1 en Y7d st ->Yeq cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybqd en cap 0).
{ intros u sh tail At _;exact(Ybqk en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya1 en p s -> (Yq8 p/\Yeq cap(globals s)) \/excludes_site Yg3B YmW p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLt _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybqi en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeP Yg3B YmW parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbLv f In)).
+right;exact(YAN Yg3B YmW parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaU _ _ parser_outside_arena_writers _ st _ st(YJ _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QbQN.
Module QbQO.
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
Import QRt QU QT QN QJ Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEc Qaa Qcs QcF.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaj9 QbEo SiteTracker Qkm QjN Qxv QCJ.
Import QbEp Q1K QxB.
Import QbEq.
Import QbEu Qey QEw.
Definition Yg3D:=match YfVw with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition Yg3E:=match Yg3D with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg3F:=match Yg3E with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition Yg3G:=match Yg3E with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg3H(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma Yg3I {F}(s:state 64 F)k i hp dst:Ya s k hp ->eval s(Yg3H k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[Yg3H eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.
Theorem Yg3J input ctxt s0 k en u de dv dst v addr src n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfVw en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->scratchStart<=w2n addr ->lreach YfVw en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(Yjq(strlit "code")YfVw en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(Yjq(strlit "code_len")YfVw en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yg3D)en(Store de dv)u)in L.
apply Ygc in L;destruct L as[[Eq _]|(b&ls&rt&h&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
destruct(YeQP h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in*.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(Yjq(strlit "h")Yg3D x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start Yg3D x)by exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[Yg3D YfVw Yh guestFn_set_code]in L;fold Yg3E in L.
apply YeE in L;destruct L as[[Eq _]|[L|(y&Hash&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply Ygc in L;destruct L as[[Eq _]|(b1&ls1&rt1&eq&z1&E1&R1&Sh1&Got1&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in*.
cbn[Yg3E Yg3D YfVw Yh guestFn_set_code]in L;fold Yg3F Yg3G in L.
apply YeE in L;destruct L as[[Eq _]|[L|(y2&Cond&L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YE3 in L;destruct L as[[Eq _]|(w&Guard&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply Ygc in L;destruct L as[[Eq _]|(bs&lsl&rts&sl&zs&Es&Rs&_&_&L)];[discriminate Eq|].
destruct(YfVY x1(n2w 16)addr(YJ _ _ C0 _ _ Alloc) (Ydb3 input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)as(base& -> &Bound&Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(Yjq(strlit "sl")Yg3F _ _ u eq_refl L);cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold Yg3F in L;apply YeE in L;destruct L as[[Eq _]|[L|(y3&_&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as<-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+apply YeE in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
pose proof(Yg3I u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;rewrite Yo in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply Ygc in L;destruct L as[[Eq _]|(ba&la&ra&va&za&Ea&Ra&Sha&Gota&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold Yg3G in L;apply YeE in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(YdbB input ctxt s0 k(strlit "a")_ after addr D Cp(YJ _ _ C0 _ _ Cp)High Copy)as(base&A&Bound&_).
apply YeE in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(Yg3I _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yo in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbQO.
Module QbQP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Q1K QjT QgV QG QmJ Qah QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YWt.
Import Qaq Qdg QiS Qje QxB QG QbQJ Q1K QF5 QZT Qao Qa6 QaP Qcs QY Qaf QJ.
Import finite_map.
Import QbQL QbQK QbQM QCp Qac QbQN QaEv QcQ QaMl Qak QcF.
Example slice_descriptor_marks:forallb Yg38 Yg2z=true.
Proof. reflexivity. Qed.
Import QbEq QbEp QbEu QbEm QbQO QbIh QbIj QbJ0 QbIz QnJ QbK6 QFg.
Definition Yg3K {F} site f b(en:state 64 F)addr:=f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then Yfie(Yh guestFn_increment_nonce)en else if bool_decide(f=strlit "set_code")then Yfie YfVw en else if bool_decide(f=strlit "htab_set")then Yfhd site=false ->Yfhn site=false ->exists hp r,YGr en hp r else if bool_decide(f=strlit "recover_authority")then True else Yft b en addr.
Lemma Yg3L {F}(start en:state 64 F)rec cap:panSem.code start=Yi ->reached QG.entry_call start Ya1 en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->Yeq cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YGi _ _ C Depth)as(_&actual&Name&fp&sp&Fp&Sp&Range).
rewrite Cur in Name;injection Name as<-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
Theorem Yg3M input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 en ->reached Ya1 en site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yeq(w2n addr)(globals en) ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(Yg2s input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yg37(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yg3C en x(w2n addr)(Qaf.YJ _ _(proj1 M)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Inside Push))as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yg3A input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D(YbD _ _ _ _ _ _ _ _ _ At Here Enter)Ms eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3N input ctxt s0 k en entry site s f args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya1 en ->reached Ya1 en YcA entry ->reached YcA entry site s ->YN site f args ->QJ.entry_call s f args b ls rt ->scratchStart<=w2n addr ->Yeq(w2n addr)(globals en) ->Yg3K site f b(set_locals ls(dec_clock s))addr ->Yft b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(Yg3M input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YL1,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(Qaf.YJ _ _ C _ _ At)Fn Look)as ->.
exact(YfmN input ctxt s0 k _ addr D(YbD _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(YfiY input ctxt s0 k s args b ls rt addr D Enter(YbD _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(Yfhd site)eqn:Mark;[exact(Yfhh input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(Yfhn site)eqn:Rec;[exact(Yfho input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YfVL entry s site args b ls rt(Qaf.YJ _ _ C _ _ Root)Local Here Enter)as(-> &src&n&Src&Len&Small).
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfVy input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(Yfig input ctxt s0 k YfVw _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yg3J input ctxt s0 k _ u de dv dst v addr src n D(reached_trans _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(Yg3M input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(Qaf.YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfVc input ctxt s0 k _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High).
apply(YfVk input ctxt s0 k entry _ addr D Root Inside High(Yfig input ctxt s0 k(Yh guestFn_increment_nonce)_ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(Yg3M input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QbQP.
Module Q5O.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qao QbJ0 QbQP QxB QY QJ Qaq Qaf QG QZT QcF QbEm QbEp QN QT QbEq Qak QFg.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yg3O {F}(en:state 64 F):code en=Yi ->Yfie YcA en ->forall site s f args b ls rt,reached YcA en site s ->YN site f args ->Ybpg f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->forall addr,Yg3K site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:Yfie b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold Ybpg in Class;apply existsb_exists in Class as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YfVL _ _ _ _ _ _ _ C Visit Here Enter)as(-> &_);exact Child.
- intros _;pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.
End Q5O.
Module QbQQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg QbP QcC QaEr Qaf Qaq QaW QaH Qak QaEv Qaj Qab.
Local Opaque evaluate Yi guestAst.
Lemma Yg3P {F}(s t:state 64 F)v:evaluate(YbAR,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yg3Q {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya1 en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep Ya1 en/\ Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygi _ _ _ D P QG.entry_call start en Ya1 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:YbqW p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkS _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkS _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkS _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkS _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbAW in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAX in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YJ _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAR,One)))by(vm_compute;reflexivity).
unfold Y84 in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg3P _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
End QbQQ.
Module QbQR.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG QbP Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Qf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaH QJ Qfv QbL.
Import alist.
Import Qaf QG Qf0 QbP.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCQ QfG Qf0.
Import Qdg QbQQ Q81 QaEr QbP Qj5 Qaf.
Theorem Yg3R {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya1 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya1 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt/\ evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C At;destruct(Yg3Q start depth C At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkS _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbP.after_open_site in Ev;inversion Ev;subst.
destruct(YkS _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YP0 in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkS _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yecj o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNd YP0=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfD v Sh)as(child& ->)end.
match goal with E:evaluate(YfN,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
End QbQR.
Module QbQS.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QU.
Import Parameters.
Import QG Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Qf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaH QJ Qfv QbL.
Import alist.
Import QG Qf0.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCQ QdV QfG Qf0.
Import Qdg Q9X Qj5 QbQR Q9v Qgq QaX Qa5.
Definition Yg3S {F}(start o:state 64 F)msg:=exists en site w,reached QG.entry_call start Yco en/\Ya en(strlit "msg")msg/\ Yx o=Yx en/\reached Yco en root_open o/\ reached QG.entry_call start site w/\Ya w(strlit "msg")msg/\Yx en=Yx w/\ (site=Yfp \/(site=YrP(strlit "process_message") /\exists wrapper c sc m,reached QG.entry_call start YhK wrapper/\follows_route Y0Q YhK wrapper site w/\ In c[YhS;YcQ] /\reached QG.entry_call start c sc/\Ya sc(strlit "m")m/\ Ya wrapper(strlit "msg")m/\Yx wrapper=Yx sc)).
Theorem Yg3T {F}(start o:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->Yg3S start o msg.
Proof.
intros C Ro Msg;destruct(YedC start o msg C Ro Msg)as(en&Ren&Men&Gen&Path).
destruct(YbSM _ _ _ _ _ start en msg process_callers C Ren Men)as(site&w&In&Rw&Mw&Gw).
exists en,site,w;do 7(split;[assumption|]).
destruct In as[<-|[<-|[]]];[left;reflexivity|right;split;[reflexivity|]].
destruct(YeW _ _ _ _ start w ordinary_route_checked C Rw)as(wrapper&R&Route).
destruct(Yeck _ _ _ _ _ start wrapper route_callers C R)as(c&sc&m&I&Rc&Mc&Mw' &G).
exists wrapper,c,sc,m;auto 9.
Qed.
Theorem Yg3U {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya1 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya1 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt/\ evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Yg3S start o msg.
Proof.
intros C At;destruct(Yg3R start depth C At)as(prep&o&ls&rt&child&t&msg&P&Path&Same&Ro&E&Run&Bound&Arg).
exists prep,o,ls,rt,child,t,msg;do 8(split;[assumption|]);exact(Yg3T start o msg C Ro Arg).
Qed.
End QbQS.
Module QbQT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qaa QCQ QbOc QaH Qag Qjv Qai Qnh QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qfv QbL Qae Qah QU Qaw QBa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg3V input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yx depth=Yx t ->Ya o(strlit "msg")msg ->Yfze o msg ->Yl depth child 112=Word msg/\Yfze depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key&hp&H&Sized&Base&End&Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start YfN en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YXd en t _ Run)as Step.
destruct(Y56 start en(lower+1)Map(Yac _ _ _ D)U P V ltac:(lia))as(h&fp&sp& (Ptr&_) &_&Cap&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YS8 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field&Keep).
assert(C:code o=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yap _ _ opening_heap_table(YfN,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yl;rewrite M;exact Field|].
exists key,hp;split;[unfold Yn;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yl;rewrite M,Keep;[exact Slot|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbQT.
Module QbQU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh QZ QJ Qaf QG Qaj QQ QN QT Qfv QbL Qah QU Q9Y Qbv Qaw Qpk Qaa QaX QqK QKv QjV QxA Qul Qgq QdV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg3W input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YhS sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->reached QG.entry_call start YhK e ->Ya e(strlit "msg")msg ->Yx e=Yx sc ->follows_route Y0Q YhK e(YrP(strlit "process_message"))w ->memory o=memory w ->exists te,Yhv o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YJC start sc msg lower M(Yac _ _ _ D)Rc U P Time Mc)as(ptr&_&Region&Field).
destruct(Yd25 input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te&_&TEnd&MEnd&E&Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(Y2q sc e msg Gl Region)as Reg.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _ Re).
change(follows_route(Ypn++[seq_first;conditional_no])YhK e(YrP(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
assert(Cell:Yl e msg 24=Word ptr)by(unfold Yl;rewrite Mem;exact Field).
destruct(YRW e mid r msg ptr C Me Reg Cell Pre)as(-> &_).
pose proof(Yecw _ _ _ Tail)as ->.
destruct Reg as(hp&fp&sp&Ptr&Ord&Ext).
destruct(YMP e mid YdR hp fp sp C Ptr Ord Pre)as(_&_&_&Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yl;rewrite MemO,Keep,Mem;[exact E|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QbQU.
Module QbQV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qnh Qf0 QJ Qaf QG Qaj QN QT Qfv QbL QU QaX Qa5 Qgq QdV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQU Q9v QaNa QaKi QaJ.
Definition Yg3X {F}(start o:state 64 F)msg:=exists en w,reached Yco en root_open o/\Yx o=Yx w/\ ((reached QG.entry_call start Yfp w/\Ya w(strlit "msg")msg/\reached Yfp w Yco en) \/ (exists sc e,reached QG.entry_call start YcQ sc/\Ya sc(strlit "m")msg/\ reached YcQ sc YhK e/\Ya e(strlit "msg")msg/\Yx e=Yx sc/\ follows_route Y0Q YhK e(YrP(strlit "process_message"))w/\ reached(YrP(strlit "process_message"))w Yco en)).
Theorem Yg3Y input ctxt s0 k o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg -> (exists te,Yhv o msg te) \/Yg3X start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YedC start o msg C Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(YedD _ _ _ _ _ start en process_callers C Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(YeW _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(YedD _ _ _ _ _ start e route_callers C Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(YcSo _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YJ _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yg3W input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHm _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yay _ _ _ _ Pc);pose proof(Yay _ _ _ _ Steps);pose proof(Yay _ _ _ _ Pw);pose proof(Yay _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
Qed.
End QbQV.
Module QbQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOc QaH Qnh Qf0 QJ QG QN QT Qfv QbL QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfG QbQV QBa.
Definition Yg3Z {F}(start:state 64 F)lower:=forall o msg,reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->Yg3X start o msg ->(exists te,Yhv o msg te) \/Yfze o msg.
End QbQW.
Module QbQX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QbP QaH Qf0 QJ Qaf QG QN QT Qfv QbL QU QBa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaEr Q81 Qj5.
Theorem Yg3a {F}(start prep:state 64 F):code start=Yi ->reached QG.entry_call start preparation prep ->exists o ls rt child t msg,reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt/\ evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkS _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbP.after_open_site in Ev;inversion Ev;subst.
destruct(YkS _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YP0 in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkS _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yecj o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNd YP0=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfD v Sh)as(child& ->)end.
match goal with E:evaluate(YfN,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End QbQX.
Module QbQY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOc QaH Qai Qnh QZ QJ QG Qaj QN QT Qfv QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQT QfG QaG QbQV QBa QbQW QbQX.
Theorem Yg3b input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yg3Z start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx depth=Yx prep ->YF depth ev ->Yl depth ev 112=Word msg ->Yl depth msg 8=Word te ->Yl depth te 152=Word count ->count<>n2w 0 ->Yfze depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg3a start prep C At)as(o&ls&rt&child&t&m&Ro&Enter&Run& -> &Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yx depth=Yx t)in Same.
destruct(Y15 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YF in Active;rewrite G,Ev in Active;injection Active as<-.
pose proof(YXd _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,Yhv o m env) \/Yfze o m).
{ destruct(Yg3Y input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env&Empty)|Recipient].
- destruct(Yd23 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)as(Link&_&_&E&Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yl in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yl in Link,E,Z;rewrite Link in Message;injection Message as<-.
rewrite E in Env;injection Env as<-;rewrite Z in Count;injection Count as<-;contradiction.
- destruct(Yg3V input ctxt s0 k o ls rt t child depth lower m D U P Ro Enter Run T Same Named Recipient)as(Link&Words).
rewrite Link in Message;injection Message as<-;exact Words.
Qed.
End QbQY.
Module QOF.
Import Base.
Import words.
Import panSem.
Import QZ Qd6 QaQ.
Definition YNM {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=exists from(regions:word 64->N->Prop),Yl s msg 16=Word from/\Yca 20 regions from/\ Y7 s bs tx msg fence first regions.
Import Qbs QxP Qaa.
Open Scope N_scope.
Lemma Yg3c {F}(s t:state 64 F)bs tx msg fence first h top:YNM s bs tx msg fence first ->table_heap_frame s t h top ->w2n msg+176<=w2n h ->YNM t bs tx msg fence first.
Proof.
intros(sender&regions&Cell&Query&Group)Frame Limit.
pose proof Group as(h0&os&fs&ws&H0&A&_).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
exists sender,regions;split.
- unfold Yl;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yo by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YGk s t bs tx msg fence first h0 top regions Group H0(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame) (table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QOF.
Module QHz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qvz Qcq Qas Qan Qae QG QJ Qa5 QU QT.
Open Scope N_scope.
Import QeD QSa QIm QHq QlD Qb3I QZ.
Definition Yg3d {F}(e:state 64 F)(bs:word 64):=exists tx key,Ya e(strlit "tx")tx/\Yl e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg3e {F}(e site:state 64 F)msg bs:YejT site msg(YemI e) ->Yg3d e bs ->YejT site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros(key&Target&Dest&Safe&FromTx)(tx&actual&Named&Cell&Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as<-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.
Import Qww Qhj Qdl QaC Qnh QZ QOF.
Definition YPd {F}(start site:state 64 F)bo arr pl rows n bs c protected:=exists tx log buf directory floor fence e,reached QG.entry_call start Yen e/\reached Yen e YcQ site/\Yn e fence/\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybv=Some(ValWord buf) /\ w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ Ya3 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\ Yfnb site bs pl rows n bo arr tx log buf c directory floor fence/\ (forall msg first,YN6 site msg fence first ->YaW site bs tx msg fence first(YNh(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\Yeia site bs tx fence/\storage_before site tx fence) /\ exists msg first,Ya site(strlit "m")msg/\YN6 site msg fence first/\(exists gas,Yl site msg 40=Word gas/\w2n gas<=16777216) /\YNM site bs tx msg fence first/\(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) /\YejT site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg3f {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:YPd start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->exists gas,Yl site msg 40=Word gas/\w2n gas<=16777216.
Proof.
intros(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&_&m&first&Named&_&Cap&_)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as<-;exact Cap.
Qed.
End QHz.
Module QbQZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOc QaH Qai Qnh QZ QJ Qaf QG Qaj QQ QN QT Qfv QbL Qae Qad QU Q9Y Qbv Qpk Qaa QaX Qa5 QjV Qul Qgq QdV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbv Qyf QwG QHz QlD.
Local Lemma Yg3g(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.
Theorem Yg3h {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YPd start sc bo arr pl rows n bs c protected ->reached YcQ sc YhK e ->Yx e=Yx sc ->follows_route Y0Q YhK e(YrP(strlit "process_message"))w ->Yx o=Yx w -> (exists te,Yhv o msg te) \/Yfze o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&_&_&Install&mv&first&Named&Warm&_&_&Empty&key&Target& (Dest&_) &Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as((top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_) &_).
assert(Reg:YpJ sc msg).
{ apply(YbeJ start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLX start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y2q sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypn++[seq_first;conditional_no])YhK e(YrP(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVP e mid r C Pre)as(_& ->).
pose proof(Yecw _ _ _ Tail)as ->.
destruct(YMP e mid YdR top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low&High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized&Gap&Link&Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yl;rewrite Mo,Keep,Me; [exact Link|rewrite Yo by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yo by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Yg3g key Low).
right;exists key,(Yab top(n2w 96));split;[unfold Yn;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yl;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yo by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbQZ.
Module Qr1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOc QaH Qai Qnh QZ QJ QG Qaj QQ QN QT Qfv QbL Qae QU QaX Qa5 QdV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ QwG QHz QlD.
Import QbQZ QbQW.
Definition Yg3i {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YPd start sc bo arr pl rows n bs c protected.
Definition Yg3j {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start Yfp w ->lower<=clock w ->Ya w(strlit "msg")msg -> (exists te,Yhv w msg te) \/Yfze w msg.
Lemma Yg3k {F}(s t:state 64 F)msg:Yx t=Yx s ->Yfze s msg ->Yfze t msg.
Proof.
intros D(key&hp&H&Msg&Low&High&Slot).
exists key,hp;split;[unfold Yn;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yl;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Yg3l {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg3i start lower ->Yg3j start lower ->Yg3Z start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en&w&Path&Same& [Creation|Call]).
pose proof(Yay _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(Yay _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te&Empty)|Words].
+left;exists te;unfold Yhv,Yl;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+right;exact(Yg3k w o msg Same Words).
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(Yay _ _ _ _ Path);pose proof(Yay _ _ _ _ Pw);pose proof(YOz _ _ _ _ _ Route);pose proof(Yay _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo&arr&pl&rows&n&bs&c&prot&Cat).
exact(Yg3h start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qr1.
Module Qdq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbOc QaG Qao QbMq QbJ0 QxB QJ QZT QcF QbEp QT QbEq Qdg QZ QOq QFg.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5O Q1K QbOc QZT QaH.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya1 en YcA entry ->Yfze en msg/\YfuK entry.
End Qdq.
Module QbQa.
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
  Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a&&ev_stores_avoid_handles_buf se b|While _ b=>ev_stores_avoid_handles_buf se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b|Store dst value=>match Yj6 dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((48<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma Yg3m {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_buf se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFP _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGn(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGn(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(YdhR se s _ key Shape);intros x Apart.
rewrite Yhf by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFP se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg3n {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_buf se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg3m a u b t se' Ok Exact Edge).
Qed.
Theorem Yg3o {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start(Store dst value)s ->Yj6 dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yg3n root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(YdhK se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:forallb(fun item=>negb(Y2i(fst item)) ||ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y2i].
Local Lemma Yg3p {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y2i f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _(Qr0.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QEW Q8a.
Theorem Yg3q {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDE caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9H u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YPj body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(Yg3o body(set_locals ls(dec_clock caller))u(params f)e value offset v(Yg3p caller f args body ls rt Code(YeQh f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQi caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Yg3o b(set_locals als(dec_clock s))u(params g)e value offset v(Yg3p s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHu;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbQa.
Module Qm3.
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
  Import QQa QbQa.
  Definition Yg3r(ev a:word 64) :=YeR7 ev a \/(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem Yg3s {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->Yg3r ev a ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeR8 caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Yg3q caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem Yg3t {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yj6 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Ypf a s pc ls0) ->Ypf a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQf summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQj caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yj6 e)as[offset|]eqn:Place.
*exact(Yg3s caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkG _ _ _ _ _ _ _ At)Record Outside Place Address Value).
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
Theorem Yg3u {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YzJ f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Ypf a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeRA s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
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
End Qm3.
Module QbQb.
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
Import Qf2 Qym QZj QAy Qko QD6 QLR QrX Qvk QEW QKG QLd Qys Qao QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBV Qm3.
Local Example batch1_call_check_bf:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)YzJ)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_bf:YTS isW3(Qf2.bodyof b2R)b2S YzJ=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3v r:In r closed ->YpT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem Yg3w input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg3v r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3t isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _[]scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(YdxI r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdxH r Batch)).
- exact(YdxJ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)YzJ b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxK r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg3u s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem Yg3x input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qf2.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->Ypf a caller(Qf2.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller b2R args(Qf2.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3t isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf2.bodyof b2R)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEL).
- exact(YfEM scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW3(Qf2.bodyof b2R)en b2S YzJ b be p s f actual(proj1 Map)batch4_call_check_bf At Called Summary)as Standard.
pose proof(YDE caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEN scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg3u s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbQb.
Module QbQc.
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
Import QCy Qf2 QAy Qko QLR QrX Qvk QEW QKG QLd Qys Qao QbBW QyK Qcf Qav QY QdK QG QJ Qaq Qaf QN QT QaP Qp8 QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBX Qm3 QbQb.
Local Definition Yg3y f:=memb f(strlit "divmnu"::dvC).
Local Definition Yg3z(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:forallb(YaF Yg3z Yg3y)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition Yg40 f:=YzJ f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:forallb(fun r=>YTS isW1(Qf2.bodyof r)(rootS r)Yg40)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg41 r:In r closed2 ->YpT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem Yg42 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg41 r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3t isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydhh isW1 wreq1 spT _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydxg r Batch)).
- exact(Ydxi r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isW1(Qf2.bodyof r)en(rootS r)Yg40 b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg40 in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxj r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg3u s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YGI s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yj6 de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf2.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yg3s caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YZ3.
pose proof(Ydy3 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yg3z Yg3y bd=true).
{ exact(YeP _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yja a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yja a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfEW input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yja a(memory s a))Fits Own).
Qed.
End QbQc.
Module QbQd.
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
Import Qym Qf2 QAy Qko QLR QrX Qvk ShaEffect RmdEffect QdK QEW QJy QKG QLd Qys Qao QG QJ Qaq Qaf QN QT QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBU Qm3 QbQb QbQc.
Local Definition Yg43:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:forallb(fun f=>YzJ f||memb f Yg43)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_bf:forallb(fun r=>forallb(fun f=>YeRB isW3(Qf2.bodyof r)(rootS3 r)f(fun _=>false))Yg43)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma Yg44 f:isW3 f=true ->YzJ f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f Yg43.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yso in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yso;exact Other.
- apply Yso in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma Yg45 r:In r closed3 ->YpT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg46 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg45 r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3t isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydhh isW3 wreq3 spT3 _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQD r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQF r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(Yg44 f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQG r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg3u s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRi r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRj r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YeRD isW3(Qf2.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbQd.
Module QbQe.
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
Import Q8p Qf2 Qym Qko QGS QbBb QrX QEW QJy QKG QLd QqD Qys Qao QG QJ Qaq Qaf QN QT QY QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import Q93 Qm3 QbQb QbQc QbQd.
Local Definition Yg47 f:=YzJ f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:forallb(fun r=>YTS isWB(Qf2.bodyof r)nSB Yg47)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg48 r:In r closed5 ->YpT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma Yg49 {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition Yg4A {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Ypf a s body ls.
Theorem Yg4B input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf2.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->Yg4A s actual body als art a) ->Ypf a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(Yg48 r Batch)as Name.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFA input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf2.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(Yg3t isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(YfEO r Batch)Room(okH5 _ _)(sok5 _)(YfEP)).
- exact(YfEQ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU4 isWB(Qf2.bodyof r)en nSB Yg47 b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg47 in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDE caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfER r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yg3u s f _ bd als art ev a rs Cs Standard(Yg49 s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFB input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfER r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydv s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbQe.
Module QbQf.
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
Import QAT Qm3 QbQb QbQc QbQd QbQe.
Local Definition Yg4C f:=YeQs f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:YTS isWR(Qf2.bodyof mR)rS Yg4C=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_bf:YpT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_bf:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma Yg4D {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma Yg4E {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUy scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(Yg4D _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(Yg4D _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma Yg4F {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma Yg4G {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQ2 _ _ Shape).
Qed.
Local Lemma Yg4H {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(Yg4F _ _ _ Args).
exact(Yg4G s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma Yg4I {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4H s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(Yg4E s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Ybet(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.
Local Lemma Yg4J {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4H s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(Yg4E s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YcOO(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.
Local Lemma Yg4K {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg4H s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)as(off&_&_&Offset).
pose proof(Yg4E s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_bf Enter Run Flow)as(ret& ->).
pose proof scratch_word_bf as Narrow.
destruct(YbVm(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition Yg4L(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition Yg4M {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yg4L vs scratchStart ->Ypf a s body ls.
Theorem Yg4N input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qf2.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a -> @Yg4M HostMemory.HostMemory a ->Ypf a caller(Qf2.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_bf Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Yg3t isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf2.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQS)retsR_sound rrelR_sound).
- exact(YeQT scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS Yg4C b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQU scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold Yg4C in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run a).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev Code modular_portable_bf Entry Active _ _ AtSite)as Current.
exact(Yg3u s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(Yg4K s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg4I s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg4J s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(Yg4G s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQX scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbQf.
Module Qn3.
Import QQa.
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
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT QrX Qck Qag Qao QG QJ Qaq Qaf QN QT QY Qko Qcf QaP QaU QpC SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf.
Local Definition Yg4O:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:forallb(fun f=>memb f Yg4O)YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4P f:YpT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yso _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold Yg4O in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_bf:Ynj(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg4Q input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem Yg4R input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhR ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->let en:=set_locals ls(dec_clock caller)in @Yg4M HostMemory.HostMemory a ->evaluate(YhR,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yg4Q input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhR en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)as Preserve.
pose proof(YfEK en t r(Yja a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 active_writer_table)YhR en p s Code Preserve At));exact Active. }
pose proof(YJ YhR en Code p s At)as Cs.
pose proof(Qcf.entry_body s f actual bd als art Cs Enter)as ->.
destruct(Yg4P f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yg3w input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yg42 input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yg46 input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yg3x input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(Yg4B input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfG2 input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yg4N input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
  End Qn3.
Module QbQg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT QY Qbn QfZ QU1 Ql2 Qao Qag Qck.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbT6 f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Ye8(Ymw YbT6)dispatch_cell_callee Yk8=true.
Proof. vm_compute;reflexivity. Qed.
Import QQa Qm3 Qn3.
Theorem Yg4S input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yk8 mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->evaluate(Yk8,mid)=(r,last) ->YaZ r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yej Yk8 mid P Yk8).
{ refine(YzA _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Ygp _ YbT8 p Q s t rr(YJ _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YJ _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbT8 _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YhR,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YhR ls rt)by(exists vs;auto).
split.
*pose proof(YBv _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ynj(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(Yg4R input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y33 a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QbQg.
Module Qol.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu QdC QG QJ Qaf QN QT QY QaU QU1 Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam Qjr QZ Q9d.
Local Opaque guestAst.
Import QQa Qm3 QbQg.
Theorem Yg4T input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3r ev a ->Yl en ev 112=panSem.Word msg ->YiQ en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8X en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YYN en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yk8 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(Yg4S input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qol.
Module QuV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QLW QXK Qcp Qex Qam FrameIterationWork QbT QaF Qa4 Qbd QTm Ql9 QT.
Open Scope N_scope.
Definition Yg4U x:=negb(x=?86) &&negb(x=?87) &&negb(existsb(N.eqb x)YfSm) &&negb(x=?81).
Definition Yg4V:=List.filter Yg4U YfT1.
Example funded_residual_bytes_checked:Yg4V= [32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold Yg4V;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Definition Yg4W {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ List.In(w2n b)Yg4V.
Local Lemma Yg4X(test bank:N->bool)x:x<256 ->bank x=false ->test x=true ->List.In x(List.filter test(List.map N.of_nat(List.filter(fun i=>negb(bank(N.of_nat i)))YAT))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.
Lemma Yg4Y {F}(s t:state 64 F)j:after_mload_cases s t j ->YbH s t j \/Yg4W s.
Proof.
intros([Clean|([Clean|(pc&b&Pc&Fetch&Bad&J&Ji)] &NoAr)] & [Clean0|NoLoad]);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(Yg4X Yg4U Yq0(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YfSm=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybj(YaX s)pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yg4U;now rewrite J,Ji,A,L.
Qed.
End QuV.
Module QoH.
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
Import QkV Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT QNs Qka QR9 Qci Qrs Qcm Qx1 QhN QaN QRv Qdu.
Import Qnw QaI Qaa QaG SiteTracker QbM QY Qw4.
Import QwY QU1 QQa Qag Qck QhQ QZ QT Qao Qam Qai Qnr Qaf QJ Qab Qcd QG QiS Qje QQ Qah QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qai Qaf QJ QY QG QZ Qao QaG Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qcd Qab QbM.
Import QiS SiteTracker.
Import Qje Qaa Qjz QaG QQ QaI Qdu QG QJ Qaf QT QY QU1 Qao Qag Qck Qam QZ Q9d Qm3 QbQg QQa.
Import list.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qck Qag Qao QG QJ Qaf QT QY Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qaa Qnr Qnw Qol Qn3 Qjz Qje.
Import QRv.
Open Scope N_scope.
  Theorem Yg4Z input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall s t ev,reached QG.entry_call start preparation s ->YF s ev ->lower<=clock t ->evaluate(preparation,s)=(None,t) ->Yf9X s t ev) -> (forall s t ev,reached QG.entry_call start Yce s ->YF s ev ->lower+1<=clock t ->evaluate(Qcd.start_call,s)=(None,t) ->Yf9X s t ev) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4G head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcMe _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
destruct(Ybe5 start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybe6 start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YdfN input ctxt s0 k lower s D U P Site ltac:(lia))as(child&r&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Bank).
pose proof(YMN s post(YJ _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybm _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yap _ _(proj1 active_writer_table)(Qcd.start_call,x)(YJ _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yap _ _(proj2 active_writer_table)(Qcd.start_call,x)(YJ _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YF in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as<-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbQ _ _ _ _ _ _(YdJ z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Fields:Yf9X s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YF;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(Yetk child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yo in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(YdyI start head(proj1 M)At)as(r0&R0&fp&top&Fp&Top&Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as<-.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head _(prefix_entry head)))as Loop.
destruct(Ymi start _ Yb8(lower+1)M(Yac _ _ _ D)U P eq_refl Loop Time)as(h&f&sp& (_&Fp' &_) &_&_&Floor&_);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as<-.
split.
- apply(Yf9U s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b&cap&top0&B&C&_&_&Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yl head child i=Yl s child i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.
    End QoH.
Module QtI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Q1K QbQF QjT QgV QG QmJ QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YWt.
Import Relations.Relation_Operators.
Import QTd Qbq Qa4 FrameIterationWork QaG Qbu Qih Qex Qa3 Q4a QaR Qyj QaH.
Definition Yg4a {F}(x y:state 64 F):=Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y).
Definition Yg4b {F}(start target:state 64 F):=exists head before after,reached QG.entry_call start driver head/\Qbq.driver_prefix head before/\ Yg4a before after/\Yan Yar after=true/\ 31<=YfM8 before/\YfM8 after<31/\ clos_refl_trans _ Yg4a after target.
Definition Yg4c {F} root(start:state 64 F)credit:=forall s t b price n,let e:=opcode_returned b price in reached root start Yb8 s ->mapped s ->YmC s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YmC t ->Ys0(dec_clock s)t e ->Yayv e ->Ye5 s n ->2^64<=n<=credit ->Yg2d s t -> (exists ev,YF s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615) ->Yg2f s b ->Yg4b start s ->exists m,Ye5 t m/\m<n.
End QtI.
Module QbQh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbJ6 QaQ Qaxa Qhx Qdp Qc1 QJ Qaq QG QhA QaC Qbl Qa0 QaT QaL.
Open Scope N_scope.
Definition Yg4d {F}(start:state 64 F):=forall en site s xs b ls rt,reached QG.entry_call start YaM en ->reached YaM en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,Y7 call bs tx msg fence first owns/\ (forall ev tab key,YEW call warm_addresses ev tab key ->Yao call msg 152 tab).
Theorem Yg4e {F}(start:state 64 F):Yg4d start ->YfA1 start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs&tx&msg&fence&first&owns&Tables&Address).
set(call:=set_locals ls(dec_clock s))in*.
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_).
assert(Slot:YeJn call bs tx msg tab).
{ destruct field.
- destruct At as(G&Dom&Slot&_);rewrite B in G;injection G as<-.
exists bs,(block_rows++[YaJ]),YaJ;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(Yfiy call bs tx msg fence first owns tab Tables Slot)as(top&r&Ptr&Fit&Id&Ready&_).
exists top,r;auto.
Qed.
End QbQh.
Module QbQi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfG QZT Qao QG QQ QT QJ Qab QF5 QxB Qai QaH Qaj Qac QcF Q1K.
Open Scope N_scope.
Import Qa9u Qbr QSw QBa QCQ QfG Qar Qao.
Example opening_arena_check:arena_check(YqW YbRI(strlit "frame_new"))YfN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->YZ en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7l start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YXd op z ret Run)as Tick.
pose proof(Y56 start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(Yv0 _(YaD8 YbRI(strlit "frame_new")YbRJ)YfN opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaI;rewrite(f_equal snd Same:globals en=globals prep).
change(YaI(Yj prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QbQi.
Module Qmy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfG QZT Qao QG QQ QT QJ Qab QF5 QxB Qai QaH Qaj Qac QcF Q1K.
Open Scope N_scope.
Import Qa9u Qbr QSw QBa QCQ QfG Qar Qao.
Example opening_arena_check:arena_check(YqW YbRI(strlit "frame_new"))YfN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->YZ en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7l start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YXd op z ret Run)as Tick.
pose proof(Y56 start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(Yv0 _(YaD8 YbRI(strlit "frame_new")YbRJ)YfN opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaI;rewrite(f_equal snd Same:globals en=globals prep).
change(YaI(Yj prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End Qmy.
Module Q5T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf Qch Ql7 Qvw Qv2 ProtectedGlobal Qq4 Qkb QaA Qbw Qav.
Import QbA QkC QiP.
Import panSem.
Import Qad QN Qkb Qbw QQ QT QJ QaA.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QlJ QG QkC Qaq Qch Qvw Ql7 QiP Qtw QBV Qtb Qbw Qv2 QzD QfT.
Import Qaf FrameIterationWork Qa4.
Import QBy Qai QBW QCD.
Import SourceSemantics.
Import QT QN Qj4 QaA QbL QsC Qmk Qao Qa6.
Import MessageFields Qkb.
Import alignment.
Import QG5 QQ Qar Qad.
Import extra.
Import finite_map alist.
Import QJ Qaf Qav QIS QJk QG Qbg QaH QXB Qbb QT QaA Qao QN QQ Qa6 QuX QbZ.
Import Qci QaeF QaF QiP.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yg4f(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release") |_=>false end.
  Definition Yg4g:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QXB.YCj).
Example fp_family_table:forallb(YaF Yg4f Yg4g)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Yg4f Yg4g Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Definition alloc_site(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "frame_mem_alloc") |_=>false end.
Example alloc_site_checks:forallb(YaF alloc_site YmW)(functions guestAst)=true/\ forallb(YaF alloc_site YjX)(functions guestAst)=true/\ excludes_site alloc_site YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg4h {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
destruct alloc_site_checks as(A&B&C).
apply(Yli alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Definition Yg4i(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Yg4j floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Yg4i floor g ->Yg4i floor h.
Proof. intros E(fp&Fp&L);exists fp;rewrite E;auto. Qed.
Lemma Yg4k floor g h:(forall k,List.In k YJJ ->FLOOKUP h k=FLOOKUP g k) ->Yg4i floor g ->Yg4i floor h.
Proof. intros Eq;apply Yg4j,Eq;right;left;reflexivity. Qed.
Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site Yg4f Yg4g root=true.
Hypothesis RootSafe:Yq8 root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s.
Lemma Yg4l(s:state 64 F)p f args:reached root en p s ->YN p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaU Yg4f Yg4g fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yg4f]in Good;rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma Yg4m p s q u:reached root en p s ->YbLq p s q u ->YZO(Yg4i floor)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YJ _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLr in Ex;rewrite D in Ex;pose proof(Yb2p _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Yg4j floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaze in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YJJ)by(right;left;reflexivity).
exact(Yazc 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(Yg4l s p _ args Site Here(or_introl eq_refl)).
- apply(Yg4j floor(globals s));[|exact Ord].
refine(YuO _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Yg4j floor(globals s));[|exact Ord].
refine(YuO _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yeb _ _ _ _ _ _ _ _ Yz4 Look)as(n&_&N& ->).
destruct(Yzk n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
apply(Yg4j floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(Yeb _ _ _ _ _ _ _ _ QaA.release_lookup Look)as(w& -> &W& ->).
destruct(YaCt _ _ _ s t w v Look Run)as(G&_).
apply(Yg4j floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) & (O1&O2&O3&O4&O5&_)).
destruct(YdGq(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_&_&G&Le&_).
destruct Ord as(fp0&F0&L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as<-.
exists(Yab fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(Yg4l s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma Yg4n x:reached root en(fst x)(snd x) ->Yq8(fst x) ->YZO(Yg4i floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLg YJJ(Yg4i floor)_ lower p s(YJ _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Yg4k;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YbLt p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YOf _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Yg4m _ _ _ _ Site Writer).
Qed.
Theorem Yg4o r t:evaluate(root,en)=(r,t) ->Yb2a r ->lower<=clock t ->Yg4i floor(globals en) ->Yg4i floor(globals t).
Proof. intros Run Ok Low Init;exact(Yg4n(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.
Example dispatch_directly_safe:Yq8 Yz.
Proof. intros k In;vm_compute;reflexivity. Qed.
  Theorem Yg4p {F}(en t:state 64 F)floor lower r:code en=Yi -> (forall p s args,reached Yz en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s) ->evaluate(Yz,en)=(r,t) ->Yb2a r ->lower<=clock t ->Yg4i floor(globals en) ->Yg4i floor(globals t).
Proof.
intros C Ar;exact(Yg4o Yz en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q5T.
Module QbQj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qa6 QDC Qhw Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 QzF.
Import Qa3 Qoa Qa6.
Import ProtectedGlobal Qau Qa8.
Import QLu QaM QIL QCI.
Import QT QfG QaH QJ QaR Qab.
Import Qao FrameIterationWork.
Import Qkt Qa4 Qex QcI Qbq Qhw.
Import finite_map alist.
Import extra.
Import QT QJ QPa QPO Qoz Qtb QbL Qao QBF.
Import list.
Import Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3.
Import QjT Qbz Qgz QbM.
Import ProtectedGlobal.
Import QkC QiP QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH Qbb QT Qao Qa6 QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yg4q {F}(start s:state 64 F):YbZ start s ->YbZ start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
destruct(YXf start s(dec_clock s)root stack ev rec tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.
    End QbQj.
Module QbQk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa Qaz Qap Qcp Qa6 QDC Qhw Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qar Qa4.
Import SourceSemantics.
Import QJg QDb.
Import panSem.
Import Qbz Qar Qao Qaa Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qa6 Qmk.
Import Qaa Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 Qcp QzF Qos.
Import Qa3 Qoa Qa6.
Import ProtectedGlobal Qau Qa8.
Import QLu QaM QIL QCI.
Import QG QT QQ QfG QaG QaH QJ Qap Qaz QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QHZ Qar QDb Qkt Qa4 Qex QLW Qvt QEC QbE QYd QcI QXK Qbq Ql9 QJg Qhw.
Import finite_map alist.
Import extra.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF.
Import list.
Import QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3.
Import QjT QLW Qbz Qgz QEC QbM QYd.
Import ProtectedGlobal.
Import QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH Qbb QT Qaa Qao QQ Qap Qaz Qa6 QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qar QmD QHZ Ql9 Qvt QLW QbE QEC QXK Qem.
Import Base.
Import QG QQ QT.
Import QaG Q8V FrameIterationWork Qex Qcp Qgz QbW QaH Qap Qaz Qao Qar.
Import QRI.
Import Qvt QLW QEC QXK QFi QCW QYd Ql9.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg4r {F}(start s t:state 64 F):YbZ start s ->evaluate(YR,s)=(None,t) -> (forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdO s t ev rec) -> (forall ev,YF t ev ->Yae t ev) -> (forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YbZ start t.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Run Obs BufT Mono.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Obs ev rec Live Fr Gap)as(Next&Keep).
destruct(YXf start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfE3 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(YfzI s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Lemma Yg4s {F}(s t:state 64 F)j:YbH s t j ->YrZ s t j.
Proof. intro C;unfold YrZ,YfTk,YfTj,QXK.after_mload_cases,YfSo;repeat split;left;exact C. Qed.
  Theorem Yg4t input ctxt s0 k x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped(dec_clock x) ->YbZ start(dec_clock x) ->YZ(dec_clock x) ->evaluate(YR,dec_clock x)=(None,y) ->source_work YE YR(dec_clock x)=Some j -> (forall ev,YF y ev ->Yae y ev) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YfDy(dec_clock x)y j -> (YrZ(dec_clock x)y j ->YbZ start y) ->YbZ start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in*.
assert(T:(forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdO s y ev rec) ->YbZ start y)by(intros O;exact(Yg4r start s y Bh Run O P1 P2)).
destruct(classic(YfJo s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YfJp s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbH s y j))as[Cl|NC];[exact(Res(Yg4s s y j Cl))|].
destruct(classic(YfSn s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(YfSp input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfSo s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfSr s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YfSs s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~YfSq s).
{ intro MF;apply NPM;apply(YfTa s);[|exact MF].
exact(Ydcc(dec_clock s)s eq_refl(proj2(YfzN start s Bh))). }
destruct(classic(YfTi s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(YfTh false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(YfTc true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(YfTh true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Yg2L s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg2M s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
    End QbQk.
Module BBPc.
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
Import Qg1 QkV Qb6 QbJ Qaw QdI QaH Qa4 FrameIterationWork.
Import Qvi QfF QaR Qbq QL3 QjT QNs Qka QR9 QtN Qcn Qci Qar Qrs Qp4 Qcm Qx1 QhN QhC Qej Qbm QSw QbP QaN QRv Qap Qaz QqX QfN Qxn Qaj Qd7 QaA QMy QzE Qdu Qbn Qbc QcZ Q3l QaJ QbD QgH QbOb QU.
Import Qnw Qhh Qm4 QaI Qaa QaU QbK QaG SiteTracker QbM QY QNj Qw4 Qc5.
Import QwY QU1 QQa QfZ Qag Qck Qcs Qcf Qk2 QhQ Qak Q3c Qyt QdZ QUa QZ QT Qd5 Qao Qam Ql2 Qai QdC Qnr Qdt Qaf QJ Qab Qcd QuL QN QG Qis QZ8 Qi0 Q9R QbMk Q0y Q6n Qb1 Qrj Qdg Qca QiS Qje QkG Qc1 Q1y QhA QQ Qah Qac Qaq Qvh QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QTg QT QEd QU Qan Qah Q6Z Q9Q Qm2 QaE QQ QbM Qa9 QfO Qac Qai QdK Q4k Qaf Qaq QJ QbD QY QN Qdf QG Qay Qby Qak Q2Q Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcR QcF QcQ Qzv QcX Qaj.
Import Parameters.
Import extra.
Import QTp Q5M Qbj Qdt Qc1 Qvh Q1K Q33 QZT QRM QRD QcF Qcs QxB Qu2 QF5 QOq Qa6 Qaw.
Import Qlw Qdq QZ8 Qob QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 Qys QfO QpC Qd2 Qav Qis QbB0 Qai QcE Qcd QuL QcQ Qb1 Qab QbM.
Import QiS SiteTracker.
Import Q6X Q3c Q1c QzE Qje Qaa Qjz QaG QQ Qk2 QdZ QbK QcV QaI QaV Qap Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Ql2 Qao Qag Qck Qam Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT Qys QrX Qko Qcf QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Ql2 Qnr Qnw Qol Qn3 Qjz Qlw Qis Qje QRv QkZ Q6X QdS Qg1 Qn6.
Import QfG Qt6 Qcd Qj2 QKf QaD QaA.
Import QsQ Qkr QaB QMp QMv QrA QdH QdD QMc Qzp Qwg QaK Qml QGK Qsa QUL QHZ Q3I Q3L QYb.
Import Q2o QbM QfF QbEM QUw QFi.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao QaG QlI QaH FrameIterationWork QJ Qab.
Import QmZ QaC Qdl Qbs QQ Qag ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam Qe7 QlM QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft QeU Qmr Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qnb Qej Qk1 QE8 QK7 Qqr QCs QuJ Qy1 QAc QaI QdZ Qck QqX Qcn QDU Qca Qbm QtN QLY Qcp QbT Qa6 QQ9 QDC Qvi Qhw Qub QbW Qwi Qa3 Qbz QfN Qd5 QNt QPj Qgz QjT Qe0 Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar QLZ QSk Quv Q5w QDb Qkt QL3 Qa4 Qb1 QkL Qvh QV1 Qci QbN Qex QxS Q87 Qx2 QAk QgI QVQ QcR Qf3 Qih Qb7 QcE Qx4 QbED Qjs QoS QJg Qio Qy2 Q4N QlF QbJ QbEE QbEF QbEG QT5 QbEH QbEK QLW Qvt Qxe Ql9 Q2D QRw QbE QqC QaJ QbQA QmH QuV Q4a QXK QAU QoH QtI QbQP Q5O Qdw QbQh Qc1 Qai QlB QYd QEC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Quq Qs2 QDa Qvi QcE QfF QAk Qlw Qdt Q33 QbQF QbQG Qb1 QbQH QtP QjT QkL QbQE QfS QgV QgW QmJ Qg6 Qpg QdP Qb8 Qb7 QbQi Qdq Qmy Qr1.
Import Q1K QfG Q0y Q2o QZT QcF Qc1 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdC Qrj QhA QOq QF5 Qye QxB Qxq Q0N Q95 QNQ QEB QNJ Qaq QTE Qm8 QlB QXK Qvh QFi Qai Qdg Qcs Qaf Qu2 QRD QRM Qag Qck QYd QEC.
Import QaG Qaj Q8V QmH Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qd5 Qar Qbd.
Import Qmb QCW Qdw.
Import Relations.
Import QrP QTd Qbq QCW Qai QcE QaJ Qcm QqC Qa4 FrameIterationWork QU QaG Qaa Qbu Qih Qex Qa3 QY Qac Q4a QZ QaR Qb6 QbJ Qmb Qyj Qyi QaH.
Import QtI QJg QDb Qb1 QfF QDa QCf Quv QbN.
Import panSem.
Import QQT Qbu Quv QCf Qbz Qar Qp4 QcQ Qej QtN Qao Qaa QZ Qa3 QaI Qab QNt Qcn.
Import lemmas.
Import QT QN QU Qke Qt7 QQ QMZ QJH QaZ QaY Qls Qt1 QdL.
Import asm.
Import QPI Qqb QeI QB2 Qm5 Qnv Qp5 Qbr Qqo Qbt Qpn Qmf QbQ Qap Qaz Qbf Qa1 Qax QeR Qam QaI QaN Qa6 Qmk Qta.
Import QiF QZ Qaa Qkb Qar QhT Qj4 QaO QfR.
Import alignment.
Import QsL Qck QE6 QjD Qtb Qcs Qvn Qcu.
Import QP8 QSx Qej QjZ QeY QaG Qds.
Import QLb QYo QE8 Q9u QXh QrA Qgj Qih FrameIterationWork Qcp.
Import Qyh QdE Qff QcG QfX QeU Qbn QaB Qbe QqO QFP QSd QT8 QBm QzF QuO Q9L Qsy QTA QbA Qmo Q7t QbA4 QR7 QbA2 QVc QSy QC5 QTD QbA3 QCc QBx QuM QdS QV4 Qos QUX QbA9 Qjh Q67.
Import QK6 Qsa Qai Qap Qaz QT QN Qqt QgP Qam QaY QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QeR QCe Qk4 QsO Qcx QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QSb QDb QbE QcI QXK Qbq Ql9 QkL QJg Qhw.
Import finite_map alist.
Import QN QT QJ Qaf QU QyL QaO QbI Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBF Qhh Qaj QbJ QQ QGG QRQ QbK Qcu QsL Qc5 QbA Qcs Qvn QFC QgG Qkt QU5 QjD QE6.
Import QdI Qbp QY Qa4 FrameIterationWork Qug.
Import Qon Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar Q2G Qo8 QmU QjH QuK Qr8 Qi2 QbY QHx QAK Q4p QtV QsS Qe4 Qe5 QsP Qi5 QjK Q5o QTa QTu QpJ Qf4 Q6a Qkk Q5I Q6m QSV QUP Qak QbQ QYI Q7i QXa QoB.
Import Qa4 FrameIterationWork QvO Qzk QZ Qbf QaR QfR.
Import QA9 Qih Qa3 Qf0 Qhb Qyj QRC QbN Qb4 QpE Qtv Qmv QFR Qon Q6y Qb1 Qgz QYd QmD.
Import Qaq Qaf Qch Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ QmR QA2 QkZ Qav.
Import QbA QY QaJ QYC QkC QiP Qd2 Q8g Qad Qax QN QU Qew Qqk Qa1 Qkb Qbw Qda Qbr QQ QT Qfx QaB QnL QgB QlK Qph Qkd QJ QpI QiN Qp3 QnQ QmP QmT Qdd Qap Qbt Qi6 QaA QeA Qet QhS Qpm.
Import alist.
Import panProps.
Import Qmc QqV Qpw QgE QcW QpF Qs7 Qs3 QfI QaY QlK Qdx Qdb Qnn Qaj Qjf.
Import Qgb Qr6 QrV Qqg Qqj Qtn Qtq Quo Qts QtA Qs0 Qtx Qlv Qt4.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Import Qtt QrW Qlg Qo4 Qq9 Qtd QrC QaM Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ Qbp Qan QlY Qcr QlJ Qps QcT Qah Qaw QbI Qm1 Qm6 QkC Qaq Qcj Qch Qg0 Qvw Ql7 Qtw QBV Qtb QkU Qbw Qv2 Qag QvV QzD QA2 QmR QaJ QfT Qa4 QBy QAE QbF QBW QCD QCY Qj4 QbL Qet QfD Qwv QsC QaO Qc5 QlV Qmk QxU QeR QkB QB5 Qft QvT.
Import MessageFields Qkb.
Import QRi Qnc QG5 QyH.
Import Qad QY8 Qaf Qav QbP QIS QaW QJk QG QdW Qb8 Qbg QP0 Qdg QaH QXB Qc9 Qbb QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF Qam QaI QaN Qap Qaz Qhm Qa1 QaL QZ Qa6 QoC Qe7 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ Qo6 QaeF Q1U QiP QaF Qqx QcG QcR Qab QbT Qsb QaZ.
Import FrameIterationWork Qon.
Import QJ QY QbB Qbe Qzw Qai QaV Qar QmD Q5T Qci Qcm Qkr QHZ QkL QVj QU3 QOA QL8 Qzq QlQ QWg QRw QbE QkE QGv QGa QTd Qem Qbu Qcl QRI QEL Qwf Qxe QlW QuM QNn Qwg QbQj Qvt QLW QEC QXK QFi QCW QYd Ql9.
Import QbQk QsQ QlF.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yg4u {F} root(start s t:state 64 F):panSem.code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybo mid/\evaluate(YeC,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yj mid=Yj s/\evaluate(Ybo,mid)=(None,fin) /\t=YcU s fin(strlit "done")) \/ (exists pc u,let call:=Ybj(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Yks s u pc).
Proof.
intros C At E;destruct(YbMv _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya2 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YeC(YaX s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMw _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaC YE Yz(Ybj(YaX s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yai2(Ybj(YaX s)pc)u n C Call N);unfold Ybj,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaC YE Ybo last)as(j&J);destruct(Yai1 _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Pc|auto].
Qed.
Theorem Yg4v input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~YrZ(dec_clock x)y j -> ~(Ydcb a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YHb a ->YHb u) -> (YrZ(dec_clock x)y j ->YbZ start y) ->YbZ start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YrZ(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbH(dec_clock x)y j)by(intro C;exact(NAS(Yg4s _ _ _ C))).
destruct(Yg4u _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaC YE Ybo mid)as(j' &J').
apply(YCq(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YF y ev ->Yae y ev).
{ assert(Live:YHb(dec_clock x))by exact(proj2(YfzN start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YHb y).
{ subst y;set(a:=Ybj(YaX(dec_clock x))pc)in*.
pose proof(Ydcc(dec_clock x)a eq_refl Live)as La.
destruct(YT9 a u Body)as(op&Fetch);apply(Ydcc u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(Ydcb a op))as[C|Bad];[exact(Ydcd a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcZ a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
exact(Ydcl(w2n op)(YaY a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YPq a _ ev rec eq_refl Stack)Call Flow).
- exact(Ydci(w2n op)(YaY a(w2w op))z ev rec r Sw eq_refl Ma Fr(YPq a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' &rec' &_&_& (Sy&Bf)).
unfold YF in Ev;pose proof(proj1 Sy)as Ev';unfold YF in Ev';rewrite Ev in Ev';injection Ev' as<-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4i(w2n fp)(globals(Ybj(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4h start s p lower M(Yac _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4p _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(YfzM start(dec_clock x)y j Mi(Yg4q start x Bx)Arena Run W P1 P2(fun Un=>Yg4t input ctxt s0 k x y j D Inside Mi(Yg4q start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.
  Definition Yg4w {F}(start:state 64 F)lower:= (forall head x y j pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~YrZ(dec_clock x)y j -> ~(Ydcb a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YHb a ->YHb u) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
Theorem Yg4x input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg4w start lower ->YfzP start lower.
Proof.
intros D start U P(OtherB&Short)head x y j At Past On Run Next Cut Bx W.
exact(Yg4v input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.
Module QoO.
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
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qci Qcm Qap Qaz Qdu.
Import Qnw SiteTracker QbM QY Qw4.
Import QwY QU1 QQa QhQ QT Qao Qam Qai Qnr QJ Qab QG QiS Qje QQ Qah Qac QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QJ QY QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ QT QY QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import Qkr Qwg QHZ.
Import QbM QUw QFi.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qam Qff Qac QeU QaF Qaz Qap QCs QbT Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qcm Qbq QG Qaw QaR Qah Qkt Qa4 Qci Qex QLW Qvt Ql9 QAU Q5O Qai QEC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah QY Qab QF5 QxB QFi Qai QEC.
Import Q8V Qam FrameIterationWork QbT Qex QaF Ql9 Qgz QaH Qap Qaz Qao.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qcm Qa4 FrameIterationWork Qex Qa3 QY Qac QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import Qff QeU QzF Qos.
Import Qai Qap Qaz QT Qam QQ Qao Qa3 Qoa Qa6 Qac QY Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq Ql9.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import QY Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QY QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah Qaw QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ QY Qai Qci Qcm Qkr QHZ Qem QRI Qvt QLW QEC QFi QCW.
Import Qam Qbs QaF Ql9 Qwg QU2 Qub Qgz Qbz QAt Qbb Qa6 QCs.
Import BBPc QCs Qwg Ql9.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg4y(op:word 8):Yq0(w2n op)=true -> ~(Yxy YcP 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold Yq0 in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold YdC0 in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;lia.
+unfold YdBG in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.
  Lemma Yg4z {F}(s y:state 64 F)j pc(op:word 8):eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w op)) ->~YrZ s y j -> ~(Ydcb(Ybj(YaX s)pc)op \/95<=w2n op<=127 \/144<=w2n op<=159) -> (w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/YfSn s \/YfSq s \/YfTi s \/YfTc true s \/Yg2L s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(YfSn s))as[A|NA];[right;right;left;exact A|].
destruct(classic(YfSq s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YfTi s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(YfTc true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Yg2L s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~YfJo s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(Yq0(w2n op))eqn:E.
- left;apply(Yg4y op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.
Import QUw QEC Qci Qcm.
  Definition Yg50 {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=forall head x y j pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~YrZ(dec_clock x)y j ->C(dec_clock x)op ->YHb a ->YHb u.
Definition Yg51 {F}(start:state 64 F)lower:=Yg50 start lower(fun _ op=>w2n op=231 \/w2n op=232) /\Yg50 start lower(fun _ op=>w2n op=86 \/w2n op=87) /\ Yg50 start lower(fun s _=>YfSn s) /\Yg50 start lower(fun s _=>YfTi s) /\ Yg50 start lower(fun s _=>YfTc true s) /\Yg50 start lower(fun s _=>Yg2L s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
  Theorem Yg52 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg51 start lower ->Yg4w start lower.
Proof.
intros D start U P(Ext&Jmp&Ari&Byt&Wid&Sho&Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Yg4z(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfTZ a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.
  End QoO.
Module QbQl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ Qaa Qff Qak QbD Qaq Qac QeU Qmr QbK QaF Qbn Qaj Qmn Qnb Qk1 Qa6 QdM Qmk Qj4 Qej Qbb.
Import asm.
Import lemmas.
Import QadN QadP Qdu QadQ Q26 Qbc Qcn Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QRI Qxe QadQ Qcn QDC Qa3 Qub Qwi QAt Qbz Qmr Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import QT QN Qa2 Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QdM QZ Qaa Qff Qak QbD Qaq Qac QeU Qmr QbK QaF Qbn Qaj Qmn Qnb Qej Qk1 QbE Qcn Qfs Qsa QdS QGK QHZ Qxe.
  Lemma Yg53 {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcR stmt s(fun x=>Yjo x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>Yjo x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd8t ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCs f Check))as K.
exact(YbK key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yg8 z ev ->Yae z ev ->P z)by(intros St Buf;split;[unfold Ya7;tauto|exact Buf]).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9D x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ydbz x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yee x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YEj x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yee x _ ev eq_refl Gx)).
Qed.
  Theorem Yg54 {F} conditional(s t:state 64 F)ev rec r:mapped s ->YH ev ->Yjo s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->Yjo t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Yjo x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ytt x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yej(jump_body conditional)s P(jump_body conditional)).
{ refine(YdC5(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev&Cur&Empty&St) &Buf).
assert(A:eval x(YfH(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdJ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdC3 jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YNo _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yl y ev i=Yl x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
*split;[unfold YF in*;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word in*;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
*apply(Yjs x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold YnG in I;lia|exact Buf].
+intros x res y At L E Good;exact(Ys7 q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Ytt x z ev rec Eq L).
+exact(YpZ(jump_body conditional)s P T YcP(Yg53(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
  Theorem Yg55 {F} conditional(s t:state 64 F):mapped s ->eval s Yaq=Some(ValWord(n2w(YGK conditional))) ->evaluate(Yz,s)=(None,t) ->YHb s ->YHb t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcZ s t ev rec(n2w(YGK conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YGK conditional)));intros z r Run Good.
destruct(Ye1k conditional)as(Route&Look).
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r Route Look eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Yg54 conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);destruct o as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QbQl.
Module BBJump.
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
Import Qg1 QkV Qb6 QbJ Qaw QdI QaH Qa4 FrameIterationWork.
Import Qvi QfF QaR Qbq QL3 QjT QNs Qka QR9 QtN Qcn Qci Qar Qrs Qp4 Qcm Qx1 QhN QhC Qej Qbm QSw QbP QaN QRv Qap Qaz QqX QfN Qxn Qaj Qd7 QaA QMy QzE Qdu Qbn Qbc QcZ Q3l QaJ QbD QgH QbOb QU.
Import Qnw Qhh Qm4 QaI Qaa QaU QbK QaG SiteTracker QbM QY QNj Qw4 Qc5.
Import QwY QU1 QQa QfZ Qag Qck Qcs Qcf Qk2 QhQ Qak Q3c Qyt QdZ QUa QZ QT Qd5 Qao Qam Ql2 Qai QdC Qnr Qdt Qaf QJ Qab Qcd QuL QN QG Qis QZ8 Qi0 Q9R QbMk Q0y Q6n Qb1 Qrj Qdg Qca QiS Qje QkG Qc1 Q1y QhA QQ Qah Qac Qaq Qvh QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QTg QT QEd QU Qan Qah Q6Z Q9Q Qm2 QaE QQ QbM Qa9 QfO Qac Qai QdK Q4k Qaf Qaq QJ QbD QY QN Qdf QG Qay Qby Qak Q2Q Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcR QcF QcQ Qzv QcX Qaj.
Import Parameters.
Import extra.
Import QTp Q5M Qbj Qdt Qc1 Qvh Q1K Q33 QZT QRM QRD QcF Qcs QxB Qu2 QF5 QOq Qa6 Qaw.
Import Qlw Qdq QZ8 Qob QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 Qys QfO QpC Qd2 Qav Qis QbB0 Qai QcE Qcd QuL QcQ Qb1 Qab QbM.
Import QiS SiteTracker.
Import Q6X Q3c Q1c QzE Qje Qaa Qjz QaG QQ Qk2 QdZ QbK QcV QaI QaV Qap Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Ql2 Qao Qag Qck Qam Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT Qys QrX Qko Qcf QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Ql2 Qnr Qnw Qol Qn3 Qjz Qlw Qis Qje QRv QkZ Q6X QdS Qg1 Qn6.
Import QfG Qt6 Qcd Qj2 QKf QaD QaA.
Import QsQ Qkr QaB QMp QMv QrA QdH QdD QMc Qzp Qwg QaK Qml QGK Qsa QUL QHZ Q3I Q3L QYb.
Import Q2o QbM QfF QbEM QUw QFi.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao QaG QlI QaH FrameIterationWork QJ Qab.
Import QmZ QaC Qdl Qbs QQ Qag ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam Qe7 QlM QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft QeU Qmr Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qnb Qej Qk1 QE8 QK7 Qqr QCs QuJ Qy1 QAc QaI QdZ Qck QqX Qcn QDU Qca Qbm QtN QLY Qcp QbT Qa6 QQ9 QDC Qvi Qhw Qub QbW Qwi Qa3 Qbz QfN Qd5 QNt QPj Qgz QjT Qe0 Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar QLZ QSk Quv Q5w QDb Qkt QL3 Qa4 Qb1 QkL Qvh QV1 Qci QbN Qex QxS Q87 Qx2 QAk QgI QVQ QcR Qf3 Qih Qb7 QcE Qx4 QbED Qjs QoS QJg Qio Qy2 Q4N QlF QbJ QbEE QbEF QbEG QT5 QbEH QbEK QLW Qvt Qxe Ql9 Q2D QRw QbE QqC QaJ QbQA QmH QuV Q4a QXK QAU QoH QtI QbQP Q5O Qdw QbQh Qc1 Qai QlB QYd QEC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Quq Qs2 QDa Qvi QcE QfF QAk Qlw Qdt Q33 QbQF QbQG Qb1 QbQH QtP QjT QkL QbQE QfS QgV QgW QmJ Qg6 Qpg QdP Qb8 Qb7 QbQi Qdq Qmy Qr1.
Import Q1K QfG Q0y Q2o QZT QcF Qc1 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdC Qrj QhA QOq QF5 Qye QxB Qxq Q0N Q95 QNQ QEB QNJ Qaq QTE Qm8 QlB QXK Qvh QFi Qai Qdg Qcs Qaf Qu2 QRD QRM Qag Qck QYd QEC.
Import QaG Qaj Q8V QmH Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qd5 Qar Qbd.
Import Qmb QCW Qdw.
Import Relations.
Import QrP QTd Qbq QCW Qai QcE QaJ Qcm QqC Qa4 FrameIterationWork QU QaG Qaa Qbu Qih Qex Qa3 QY Qac Q4a QZ QaR Qb6 QbJ Qmb Qyj Qyi QaH.
Import QtI QJg QDb Qb1 QfF QDa QCf Quv QbN.
Import panSem.
Import QQT Qbu Quv QCf Qbz Qar Qp4 QcQ Qej QtN Qao Qaa QZ Qa3 QaI Qab QNt Qcn.
Import lemmas.
Import QT QN QU Qke Qt7 QQ QMZ QJH QaZ QaY Qls Qt1 QdL.
Import asm.
Import QPI Qqb QeI QB2 Qm5 Qnv Qp5 Qbr Qqo Qbt Qpn Qmf QbQ Qap Qaz Qbf Qa1 Qax QeR Qam QaI QaN Qa6 Qmk Qta.
Import QiF QZ Qaa Qkb Qar QhT Qj4 QaO QfR.
Import alignment.
Import QsL Qck QE6 QjD Qtb Qcs Qvn Qcu.
Import QP8 QSx Qej QjZ QeY QaG Qds.
Import QLb QYo QE8 Q9u QXh QrA Qgj Qih FrameIterationWork Qcp.
Import Qyh QdE Qff QcG QfX QeU Qbn QaB Qbe QqO QFP QSd QT8 QBm QzF QuO Q9L Qsy QTA QbA Qmo Q7t QbA4 QR7 QbA2 QVc QSy QC5 QTD QbA3 QCc QBx QuM QdS QV4 Qos QUX QbA9 Qjh Q67.
Import QK6 Qsa Qai Qap Qaz QT QN Qqt QgP Qam QaY QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QeR QCe Qk4 QsO Qcx QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QSb QDb QbE QcI QXK Qbq Ql9 QkL QJg Qhw.
Import finite_map alist.
Import QN QT QJ Qaf QU QyL QaO QbI Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBF Qhh Qaj QbJ QQ QGG QRQ QbK Qcu QsL Qc5 QbA Qcs Qvn QFC QgG Qkt QU5 QjD QE6.
Import QdI Qbp QY Qa4 FrameIterationWork Qug.
Import Qon Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar Q2G Qo8 QmU QjH QuK Qr8 Qi2 QbY QHx QAK Q4p QtV QsS Qe4 Qe5 QsP Qi5 QjK Q5o QTa QTu QpJ Qf4 Q6a Qkk Q5I Q6m QSV QUP Qak QbQ QYI Q7i QXa QoB.
Import Qa4 FrameIterationWork QvO Qzk QZ Qbf QaR QfR.
Import QA9 Qih Qa3 Qf0 Qhb Qyj QRC QbN Qb4 QpE Qtv Qmv QFR Qon Q6y Qb1 Qgz QYd QmD.
Import Qaq Qaf Qch Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ QmR QA2 QkZ Qav.
Import QbA QY QaJ QYC QkC QiP Qd2 Q8g Qad Qax QN QU Qew Qqk Qa1 Qkb Qbw Qda Qbr QQ QT Qfx QaB QnL QgB QlK Qph Qkd QJ QpI QiN Qp3 QnQ QmP QmT Qdd Qap Qbt Qi6 QaA QeA Qet QhS Qpm.
Import alist.
Import panProps.
Import Qmc QqV Qpw QgE QcW QpF Qs7 Qs3 QfI QlK Qdx Qdb Qnn Qaj Qjf.
Import Qgb Qr6 QrV Qqg Qqj Qtn Qtq Quo Qts QtA Qs0 Qtx Qlv Qt4.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Import Qtt QrW Qlg Qo4 Qq9 Qtd QrC QaM Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ Qbp Qan QlY Qcr QlJ Qps QcT Qah Qaw QbI Qm1 Qm6 QkC Qaq Qcj Qch Qg0 Qvw Ql7 Qtw QBV Qtb QkU Qbw Qv2 Qag QvV QzD QA2 QmR QaJ QfT Qa4 QBy QAE QbF QBW QCD QCY Qj4 QbL Qet Qwv QsC QaO Qc5 QlV Qmk QxU QeR QkB QB5 Qft QvT.
Import MessageFields Qkb.
Import QRi Qnc QG5 QyH.
Import QY8 Qaf Qav QbP QIS QaW QJk QG QdW Qb8 Qbg QP0 Qdg QaH QXB Qc9 QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF QaI QaN Qap Qaz Qhm Qa1 QaL QZ QoC Qe7 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ Qo6 QaeF Q1U QiP Qqx QcG QcR Qab QbT Qsb QaZ.
Import FrameIterationWork Qon.
Import QJ QY QbB Qbe Qzw Qai QaV Qar QmD Q5T Qci Qcm Qkr QHZ QkL QVj QU3 QOA QL8 Qzq QlQ QWg QRw QbE QkE QGv QGa QTd Qem Qbu Qcl QRI Qwf QlW QuM QNn QbQj Qvt QLW QEC QXK QFi QCW QYd.
Import QbQk QsQ QlF Qcn Q9N Q9O Qad Qae QfX QQI Qxe Q9Z QUL Qam QYY QuN Qb4M Qb4N Qgp QaQ Qb5 QeC QxP Qbs QsB QaF Ql9 QEL Qwg QbD5 QU2 QdU Qub Qhw Qgz QfB Qsf Qbz QAt Qe0 QbW Qma Qqr QM2 QM9 QME QO5 QuE Qeb Qbb QOI Qa6 Qom QaY QfD Q0W Q23 Q3a Qad1 QTY QCs.
Import BBPc QCR QCs Qwg Ql9.
Import QUw QEC Qci Qcm.
Import QoO QbQl Qxe.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg56 {F}(start:state 64 F)lower:=Yg50 start lower(fun _ op=>w2n op=231 \/w2n op=232) /\ Yg50 start lower(fun s _=>YfSn s) /\Yg50 start lower(fun s _=>YfTi s) /\ Yg50 start lower(fun s _=>YfTc true s) /\Yg50 start lower(fun s _=>Yg2L s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg56 start lower ->Yg51 start lower.
Proof.
intros D start U P(Ext&Ari&Byt&Wid&Sho&Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Yg55 false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg55 true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBJump.
Module QbQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qff QfX QeU QaF Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QRI QEL Qxe QlW Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QlW Qajj QHZ QGK Qsa Qcn Qab Qaj QQ QT QN Qao QZ Qbn Qff QfX QeU QJ QarA Qa3D Qbd QaF QbL.
Import extra.
Import QQ Qaj Qcn.
Import Qajj Qsa QGK QHZ QbAi QEL Qxe QarA.
  Lemma Yg57 {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjo s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->Yjo t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YPq u(set_locals(locals s)u)ev rec eq_refl).
exact(Ydcf en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YPq s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
  Theorem Yg58 {F} exchange(s t:state 64 F):mapped s ->eval s Yaq=Some(ValWord(n2w(YMy exchange))) ->evaluate(Yz,s)=(None,t) ->YHb s ->YHb t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcZ s t ev rec(n2w(YMy exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YMy exchange)));intros z r Run Good.
destruct(Ye1r exchange)as(Route&Look).
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r Route Look eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjo x ev rec ->evaluate(Ye0i a b,x)=(r0,u) ->YaZ r0 ->Yjo u ev rec)by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(Yg57 x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yeh(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->Yjo x ev rec ->evaluate(stmt,x)=(r0,u) ->YaZ r0 ->Yjo u ev rec)by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Ys7 stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,Yjo x ev rec ->Ya7 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yx u=Yx x ->memaddrs u=memaddrs x ->Yjo x ev rec ->Yjo u ev rec)by(intros x u E _;exact(Ytt x u ev rec E)).
assert(Le:Yjo(set_locals FEMPTY(dec_clock en))ev rec)by exact(YPq s _ ev rec eq_refl L).
destruct exchange.
- exact(Yf9H ev rec(fun x=>Yjo x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(Yf9G ev rec(fun x=>Yjo x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QbQm.
Module BBSwap.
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
Import Qg1 QkV Qb6 QbJ Qaw QdI QaH Qa4 FrameIterationWork.
Import Qvi QfF QaR Qbq QL3 QjT QNs Qka QR9 QtN Qcn Qci Qar Qrs Qp4 Qcm Qx1 QhN QhC Qej Qbm QSw QbP QaN QRv Qap Qaz QqX QfN Qxn Qaj Qd7 QaA QMy QzE Qdu Qbn Qbc QcZ Q3l QaJ QbD QgH QbOb QU.
Import Qnw Qhh Qm4 QaI Qaa QaU QbK QaG SiteTracker QbM QY QNj Qw4 Qc5.
Import QwY QU1 QQa QfZ Qag Qck Qcs Qcf Qk2 QhQ Qak Q3c Qyt QdZ QUa QZ QT Qd5 Qao Qam Ql2 Qai QdC Qnr Qdt Qaf QJ Qab Qcd QuL QN QG Qis QZ8 Qi0 Q9R QbMk Q0y Q6n Qb1 Qrj Qdg Qca QiS Qje QkG Qc1 Q1y QhA QQ Qah Qac Qaq Qvh QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QTg QT QEd QU Qan Qah Q6Z Q9Q Qm2 QaE QQ QbM Qa9 QfO Qac Qai QdK Q4k Qaf Qaq QJ QbD QY QN Qdf QG Qay Qby Qak Q2Q Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcR QcF QcQ Qzv QcX Qaj.
Import Parameters.
Import extra.
Import QTp Q5M Qbj Qdt Qc1 Qvh Q1K Q33 QZT QRM QRD QcF Qcs QxB Qu2 QF5 QOq Qa6 Qaw.
Import Qlw Qdq QZ8 Qob QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 Qys QfO QpC Qd2 Qav Qis QbB0 Qai QcE Qcd QuL QcQ Qb1 Qab QbM.
Import QiS SiteTracker.
Import Q6X Q3c Q1c QzE Qje Qaa Qjz QaG QQ Qk2 QdZ QbK QcV QaI QaV Qap Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Ql2 Qao Qag Qck Qam Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT Qys QrX Qko Qcf QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Ql2 Qnr Qnw Qol Qn3 Qjz Qlw Qis Qje QRv QkZ Q6X QdS Qg1 Qn6.
Import QfG Qt6 Qcd Qj2 QKf QaD QaA.
Import QsQ Qkr QaB QMp QMv QrA QdH QdD QMc Qzp Qwg QaK Qml QGK Qsa QUL QHZ Q3I Q3L QYb.
Import Q2o QbM QfF QbEM QUw QFi.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao QaG QlI QaH FrameIterationWork QJ Qab.
Import QmZ QaC Qdl Qbs QQ Qag ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam Qe7 QlM QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft QeU Qmr Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qnb Qej Qk1 QE8 QK7 Qqr QCs QuJ Qy1 QAc QaI QdZ Qck QqX Qcn QDU Qca Qbm QtN QLY Qcp QbT Qa6 QQ9 QDC Qvi Qhw Qub QbW Qwi Qa3 Qbz QfN Qd5 QNt QPj Qgz QjT Qe0 Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar QLZ QSk Quv Q5w QDb Qkt QL3 Qa4 Qb1 QkL Qvh QV1 Qci QbN Qex QxS Q87 Qx2 QAk QgI QVQ QcR Qf3 Qih Qb7 QcE Qx4 QbED Qjs QoS QJg Qio Qy2 Q4N QlF QbJ QbEE QbEF QbEG QT5 QbEH QbEK QLW Qvt Qxe Ql9 Q2D QRw QbE QqC QaJ QbQA QmH QuV Q4a QXK QAU QoH QtI QbQP Q5O Qdw QbQh Qc1 Qai QlB QYd QEC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Quq Qs2 QDa Qvi QcE QfF QAk Qlw Qdt Q33 QbQF QbQG Qb1 QbQH QtP QjT QkL QbQE QfS QgV QgW QmJ Qg6 Qpg QdP Qb8 Qb7 QbQi Qdq Qmy Qr1.
Import Q1K QfG Q0y Q2o QZT QcF Qc1 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdC Qrj QhA QOq QF5 Qye QxB Qxq Q0N Q95 QNQ QEB QNJ Qaq QTE Qm8 QlB QXK Qvh QFi Qai Qdg Qcs Qaf Qu2 QRD QRM Qag Qck QYd QEC.
Import QaG Qaj Q8V QmH Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qd5 Qar Qbd.
Import Qmb QCW Qdw.
Import Relations.
Import QrP QTd Qbq QCW Qai QcE QaJ Qcm QqC Qa4 FrameIterationWork QU QaG Qaa Qbu Qih Qex Qa3 QY Qac Q4a QZ QaR Qb6 QbJ Qmb Qyj Qyi QaH.
Import QtI QJg QDb Qb1 QfF QDa QCf Quv QbN.
Import panSem.
Import QQT Qbu Quv QCf Qbz Qar Qp4 QcQ Qej QtN Qao Qaa QZ Qa3 QaI Qab QNt Qcn.
Import lemmas.
Import QT QN QU Qke Qt7 QQ QMZ QJH QaZ QaY Qls Qt1 QdL.
Import asm.
Import QPI Qqb QeI QB2 Qm5 Qnv Qp5 Qbr Qqo Qbt Qpn Qmf QbQ Qap Qaz Qbf Qa1 Qax QeR Qam QaI QaN Qa6 Qmk Qta.
Import QiF QZ Qaa Qkb Qar QhT Qj4 QaO QfR.
Import alignment.
Import QsL Qck QE6 QjD Qtb Qcs Qvn Qcu.
Import QP8 QSx Qej QjZ QeY QaG Qds.
Import QLb QYo QE8 Q9u QXh QrA Qgj Qih FrameIterationWork Qcp.
Import Qyh QdE Qff QcG QfX QeU Qbn QaB Qbe QqO QFP QSd QT8 QBm QzF QuO Q9L Qsy QTA QbA Qmo Q7t QbA4 QR7 QbA2 QVc QSy QC5 QTD QbA3 QCc QBx QuM QdS QV4 Qos QUX QbA9 Qjh Q67.
Import QK6 Qsa Qai Qap Qaz QT QN Qqt QgP Qam QaY QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QeR QCe Qk4 QsO Qcx QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QSb QDb QbE QcI QXK Qbq Ql9 QkL QJg Qhw.
Import finite_map alist.
Import QN QT QJ Qaf QU QyL QaO QbI Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBF Qhh Qaj QbJ QQ QGG QRQ QbK Qcu QsL Qc5 QbA Qcs Qvn QFC QgG Qkt QU5 QjD QE6.
Import QdI Qbp QY Qa4 FrameIterationWork Qug.
Import Qon Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar Q2G Qo8 QmU QjH QuK Qr8 Qi2 QbY QHx QAK Q4p QtV QsS Qe4 Qe5 QsP Qi5 QjK Q5o QTa QTu QpJ Qf4 Q6a Qkk Q5I Q6m QSV QUP Qak QbQ QYI Q7i QXa QoB.
Import Qa4 FrameIterationWork QvO Qzk QZ Qbf QaR QfR.
Import QA9 Qih Qa3 Qf0 Qhb Qyj QRC QbN Qb4 QpE Qtv Qmv QFR Qon Q6y Qb1 Qgz QYd QmD.
Import Qaq Qaf Qch Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ QmR QA2 QkZ Qav.
Import QbA QY QaJ QYC QkC QiP Qd2 Q8g Qad Qax QN QU Qew Qqk Qa1 Qkb Qbw Qda Qbr QQ QT Qfx QaB QnL QgB QlK Qph Qkd QJ QpI QiN Qp3 QnQ QmP QmT Qdd Qap Qbt Qi6 QaA QeA Qet QhS Qpm.
Import alist.
Import panProps.
Import Qmc QqV Qpw QgE QcW QpF Qs7 Qs3 QfI QlK Qdx Qdb Qnn Qaj Qjf.
Import Qgb Qr6 QrV Qqg Qqj Qtn Qtq Quo Qts QtA Qs0 Qtx Qlv Qt4.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Import Qtt QrW Qlg Qo4 Qq9 Qtd QrC QaM Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ Qbp Qan QlY Qcr QlJ Qps QcT Qah Qaw QbI Qm1 Qm6 QkC Qaq Qcj Qch Qg0 Qvw Ql7 Qtw QBV Qtb QkU Qbw Qv2 Qag QvV QzD QA2 QmR QaJ QfT Qa4 QBy QAE QbF QBW QCD QCY Qj4 QbL Qet Qwv QsC QaO Qc5 QlV Qmk QxU QeR QkB QB5 Qft QvT.
Import MessageFields Qkb.
Import QRi Qnc QG5 QyH.
Import QY8 Qaf Qav QbP QIS QaW QJk QG QdW Qb8 Qbg QP0 Qdg QaH QXB Qc9 QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF QaI QaN Qap Qaz Qhm Qa1 QaL QZ QoC Qe7 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ Qo6 QaeF Q1U QiP Qqx QcG QcR Qab QbT Qsb QaZ.
Import FrameIterationWork Qon.
Import QJ QY QbB Qbe Qzw Qai QaV Qar QmD Q5T Qci Qcm Qkr QHZ QkL QVj QU3 QOA QL8 Qzq QlQ QWg QRw QbE QkE QGv QGa QTd Qem Qbu Qcl QRI Qwf QlW QuM QNn QbQj Qvt QLW QEC QXK QFi QCW QYd.
Import QbQk QsQ QlF Qcn Q9N Q9O Qad Qae QfX QQI Qxe Q9Z QUL Qam QYY QuN Qb4M Qb4N Qgp QaQ Qb5 QeC QxP Qbs QsB QaF Ql9 QEL Qwg QbD5 QU2 QdU Qub Qhw Qgz QfB Qsf Qbz QAt Qe0 QbW Qma Qqr QM2 QM9 QME QO5 QuE Qeb Qbb QOI Qa6 Qom QaY QfD Q0W Q23 Q3a Qad1 QTY QCs.
Import BBPc QCR QCs Qwg Ql9.
Import QUw QEC Qci Qcm.
Import QoO QbQl Qxe.
Import BBJump QbQm QEL.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg59 {F}(start:state 64 F)lower:=Yg50 start lower(fun s _=>YfSn s) /\Yg50 start lower(fun s _=>YfTi s) /\ Yg50 start lower(fun s _=>YfTc true s) /\Yg50 start lower(fun s _=>Yg2L s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg59 start lower ->Yg56 start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(Yg58 false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg58 true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBSwap.
Module QbQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX QbD QaU Qac QeU QbK QaF Qaj Qcn Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qa4.
Import SourceSemantics.
Import QRI Qxe QL8 QgH QuN QC7 QOA QbDH Qa6 Qcn Qy9 Qah QbCw Qa3.
Import FrameIterationWork QfD.
Import Qwi Qub Qgz QPj Qdu Qff QfX.
Import QNz SiteTracker Qaj.
Import QbD Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qcn Qwi Qub Qgz QbD2 Qah Qxe QOA QL8 Qa3 QU3 QLW.
Import QbQl Qsa QdS QGK QHZ QbCw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5A {F}(s t:state 64 F)ev rec:YH ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Yjo s ev rec ->Yjo t ev rec.
Proof.
intros Fr G Keep((V&Cur&Empty&Stack) &Buf).
pose proof(YG2 s t ev Fr Keep)as Fields.
split.
- unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(Yjs s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold YnG in I;lia|exact Buf].
Qed.
Lemma Yg5B {F} root(start:state 64 F)ev rec fuel p:mapped start ->YH ev ->Yeh(effect_function YcP fuel)p=true ->Yej root start(fun x=>Yjo x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Ys7 p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.
Lemma Yg5C input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yej QG.entry_call start(fun x=>Yjo x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>Yjo x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbN9;[exact(fun s t=>Ytt s t ev rec)| |].
- apply(Yg53 _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbN6.
+apply(Yg5B _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfLY input ctxt s0 k P D(fun x y=>Ytt x y ev rec)_ _).
*intros x y(G&H);exact(Yg5A x y ev rec Fr G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yg53 _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.
Lemma Yg5D input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yej QG.entry_call start(fun x=>Yjo x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>Yjo x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbN9;[exact(fun s t=>Ytt s t ev rec)| |].
- apply(Yg53 _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbN6.
+apply(Yg5B _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfKa input ctxt s0 k P D(fun x y=>Ytt x y ev rec) (fun x y G H=>Yg5A x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Ys7 YdCB u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good||contradiction.
Qed.
Theorem Yg5E input ctxt s0 k s t ev rec(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykk f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yej QG.entry_call start(fun x=>Yjo x ev rec)body ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjo s ev rec ->evaluate(Yz,s)=(None,t) ->Yjo t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(YdcZ s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YPq s _ ev rec eq_refl Live)Body);destruct o;exact Flow||contradiction.
Qed.
Theorem Yg5F input ctxt s0 k s z ev rec op r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start dispatcher s ->Y2j op=true ->Ya s(strlit "op")op ->YH ev ->Yjo s ev rec ->evaluate(dispatcher,s)=(r,z) ->Yah r ->Yjo z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yjo x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ytt x y ev rec Eq)).
refine(Yd8r dispatcher s P T YfKT _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Yg53 dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(YfKS input ctxt s0 k dispatcher s P D At(fun x y G H=>Yg5A x y ev rec Fr G H)site f args Ws Here).
Qed.
  Theorem Yg5G input ctxt s0 k s t(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(w2w b)) ->In(w2n b)YfSm ->mapped s ->evaluate(Yz,s)=(None,t) ->YHb s ->YHb t.
Proof.
intros D start Root Fetch Member M Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct tload_nullary_route as(R&Fn).
exact(Yg5E input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg5C input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct calldata_nullary_route as(R&Fn).
exact(Yg5E input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg5D input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:Y2j(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(YdcZ s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(Yg5F input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YPq s _ ev rec eq_refl L)Run Good).
Qed.
End QbQn.
Module QoU.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qap Qaz Qdu.
Import Qnw SiteTracker QbM Qw4.
Import QwY QU1 QQa QhQ QT Qao Qai Qnr QJ Qab QG QiS Qje QQ Qah Qac QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QJ QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM QFi.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qac Qaz Qap Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qkt Qa4 Qex QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qah Qab QF5 QxB QFi Qai.
Import Q8V FrameIterationWork Qex Qgz QaH Qap Qaz Qao.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qa4 FrameIterationWork Qex Qa3 Qac QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF Qos.
Import Qai Qap Qaz QT QQ Qao Qa3 Qoa Qa6 Qac Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI QFi QCW.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import QoO.
Import BBJump.
Import BBSwap QbQn.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5H {F}(start:state 64 F)lower:=Yg50 start lower(fun s _=>YfTi s) /\ Yg50 start lower(fun s _=>YfTc true s) /\Yg50 start lower(fun s _=>Yg2L s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5H start lower ->Yg59 start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg5G input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.
  End QoU.
Module QbQo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbK QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn Qdu Qau QRj Qa3 Qb4O QlW QgS.
Import Qgz Qub FrameIterationWork Qbq.
Import Q8V Qb4W Qgp QbQl Qsa QdS QGK QHZ.
  Lemma Yg5I {F}(s:state 64 F)ev rec site f args cost p ls rt r z:YsM f=Some cost ->mapped s ->YH ev ->YN site f args ->Yjo s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yjo z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs&Args&Look&_).
unfold YsM in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Yg53 site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as((Ev&_) &_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Words;left;rewrite Yo by lia;lia).
destruct L as((V&Cur&Empty&St) &Buf);split.
+unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+apply(Yjs s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold YnG in I;lia|exact Buf].
Qed.
  Theorem Yg5J {F}(s t:state 64 F)(b:word 8):mapped s ->Yss s b ->eval s Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YHb s ->YHb t.
Proof.
intros M(ev' &Act&Short)Fetch Run(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V&_) &_);unfold YF in Act,V;rewrite V in Act;injection Act as<-.
apply(YdcZ s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,YsM f=Some cost ->mapped x ->YH ev ->YN site f args ->forall p ls rt r0 y,Yjo x ev rec ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yah r0 ->Yjo y ev rec)by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(Yg5I x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(Yeqp ev rec(fun x=>Yjo x ev rec)(fun x H=>proj1 H)(fun x y E=>Ytt x y ev rec E)Calls(YaY s(w2w b))z(w2w b)r Short eq_refl M Fr(YPq s _ ev rec eq_refl L)Step Flow).
Qed.
End QbQo.
Module QoX.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qap Qaz Qdu.
Import Qnw SiteTracker QbM Qw4.
Import QwY QU1 QQa QhQ QT Qao Qai Qnr QJ Qab QG QiS Qje QQ Qah Qac QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QJ QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM QFi.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qac Qaz Qap Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qkt Qa4 Qex QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qah Qab QF5 QxB QFi Qai.
Import Q8V Qgp FrameIterationWork Qex Qgz QaH Qap Qaz Qao.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qa4 FrameIterationWork Qex Qa3 Qac QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF Qos.
Import Qai Qap Qaz QT QQ Qao Qa3 Qoa Qa6 Qac Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI QFi QCW.
Import Qgp Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import QoO.
Import BBJump.
Import BBSwap.
Import QoU QbQo QCW Qgp.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5K {F}(start:state 64 F)lower:=Yg50 start lower(fun s _=>YfTi s) /\Yg50 start lower(fun s _=>YfTc true s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y).
Theorem Yg5L input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5K start lower ->Yg5H start lower.
Proof.
intros D start U P(Byt&Wid&Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Yss a b)by(exists ev';exact(conj Act Cell)).
exact(Yg5J a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.
  End QoX.
Module QbQp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qar Qa4.
Import SourceSemantics.
Import QbE QkE QTd Qem Qbu Qcl.
Import QFi QGv QHZ.
  Theorem Yg5M {F} wide(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(Y8k wide))) ->mapped s ->YZ s ->YaB s ev rec ->Yae s ev/\YMg(memory s)ev=true ->evaluate(Yz,s)=(None,t) ->YHb s ->YHb t.
Proof.
intros Fetch M Arena L(Buf&Check)Call(ev' &rec' &Fr&Gap& (St' &_)).
pose proof L as((V&Cur&_) &_);destruct St' as(V' &Cur' &_).
unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
apply andb_true_iff in Check as(Al&Low).
assert(Aligned:YdK s ev)by(exists(Y8(memory s)ev 32);split;[apply Ybt|now apply N.eqb_eq]).
assert(Safe:YfMB wide s(Y8(memory s)ev 32)(Y8(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(YfTf wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfMh wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt&_) &Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QbQp.
Module QoY.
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
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qci Qcm Qap Qaz Qdu.
Import Qnw SiteTracker QbM QY Qw4.
Import QwY QU1 QQa QhQ QT Qao Qai Qnr QJ Qab QG QiS Qje QQ Qah Qac QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QJ QY QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ QT QY QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import QbM QFi.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qac Qaz Qap Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qcm Qbq QG Qaw QaR Qah Qkt Qa4 Qci Qex QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah QY Qab QF5 QxB QFi Qai.
Import Q8V FrameIterationWork Qex Qgz QbW QaH Qap Qaz Qao.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qcm Qa4 FrameIterationWork Qex Qa3 QY Qac QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF Qos.
Import Qai Qap Qaz QT QQ Qao Qa3 Qoa Qa6 Qac QY Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import QY Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QY QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah Qaw QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qci Qcm Qem QRI QFi QCW.
Import Qbs QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc.
Import Qci Qcm.
Import QoO.
Import BBJump.
Import BBSwap.
Import QCW.
Import QoX QbQp QFi.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5N {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YrZ(dec_clock x)y j ->YbZ start y.
Lemma Yg5O input ctxt s0 k lower wide:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg50 start lower(fun s _=>YfTc wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' &Pc' &Fs) &Fields);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev&rec&tail&root&stack&L&_).
exact(Yg5M wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(YeA x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.
Theorem Yg5P input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5N start lower ->Yg5K start lower.
Proof.
intros D start U P Short;split;[exact(Yg5O input ctxt s0 k lower false D U P)|split;[exact(Yg5O input ctxt s0 k lower true D U P)|exact Short]].
Qed.
  End QoY.
Module Qox.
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
Import Qb6 Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qci Qar Qcm Qap Qaz Qdu.
Import Qnw SiteTracker QbM QY Qw4.
Import QwY QU1 QQa QhQ QT Qao Qam Qai Qnr Qaf QJ Qab QG QiS Qje QQ Qah Qac Qaq QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai Qaf Qaq QJ QY QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ Qaf QT Qaq QY QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import Qkr.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qam Qaq Qac QaF Qaz Qap Qcp QbT Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar Qkt Qa4 Qci Qex QlF QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah QY Qab QF5 QxB Qaq Qai Qaf.
Import Q8V Qam FrameIterationWork QbT Qex QaF Qcp Qgz QaH Qap Qaz Qao Qar.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qcm Qa4 FrameIterationWork Qex Qa3 QY Qac QaR Qb6 QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF Qos.
Import Qai Qap Qaz QT Qam QQ Qao Qa3 Qoa Qa6 Qaf Qac QY Qar Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL Qaq QCI.
Import QcI Qbq.
Import finite_map alist.
Import QT QJ Qaf QPa QG QPO Qoz Qaq Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import QY Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import Qaq Qaf ProtectedGlobal.
Import QY QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah Qaw QkC Qaq QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qaf QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ QY Qai Qar Q5T Qci Qcm Qkr Qem QRI QCW.
Import QlF Qam Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import Qci Qcm.
Import BBJump.
Import BBSwap.
Import QCW.
Import QoY BBPc.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg5Q {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YbH(dec_clock x)y j ->YbZ start y.
Definition Yg5R {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Definition Yg5S {F}(start:state 64 F)lower:=Yg5Q start lower/\Yg5R start lower.
Theorem Yg5T input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5S start lower ->Yg5N start lower.
Proof.
intros D start U P(Clean&Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbH(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(Yg4u _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaC YE Ybo mid)as(j' &J').
apply(YCq(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4i(w2n fp)(globals(Ybj(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4h start s p lower M(Yac _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4p _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
destruct(YT9(Ybj(YaX(dec_clock x))pc)u Body)as(op&Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qox.
Module QbQq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QdM Qaa Qff Qak QbD Qaq Qac QeU QaF Qbn Qaj Qbb Qa6.
Import SourceSemantics.
Import QaZ Qff.
Import QDC Qkt Qbz QPj QjT Qbq QG QaR Qa4 QRI Qwf QgH QuN QC7 QbD QOA.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import QHJ QNz Qdu Qkj Qfs Qwi Qxe QGa QBj QN QT QU Qaa Qao QQ QbE Qar Qa6 Ql9 Qgz Qhw Qub QbW QdS Qbb Qa3 Qard QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qq0.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QT QN QfG QaH QJ QY Qa4 QaR Qab Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Qbq QaX Qcu Qeg.
Import Q0J QQ QbCU QbCY QiH QbE QbCX Qar Qq0 QbD Qaq Q9c QBj QbCP QdS.
Import QbCe QGK Qsa ProtectedGlobal.
Import Qgk QbCa QbCf Qo3 Qzn Q1V QGa QhK.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5U {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR(output_body rev)e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfNB x z ev ->P x ->P z) ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->P y/\YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDJ e x z ev rec D Bx))).
assert(ObsOut:forall a,YOH ev rec a ->forall i,List.In i YSI ->YmA(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold YmA;cbn in I.
- left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfNB x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfNG x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfNH x z ev Fr K Bf)|exact(YfNI x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((YBB(output_body rev)e Q T _(YpZ _ _ Q T YfNM _ M 5)M YfIn _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNM in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfNN x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfNN x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfIq _ Mark)as(i&Off& ->).
destruct(YfIz e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YSI)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Import QGK Qsa QdS QGa.
  Lemma Yg5V {F}(start e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(Yg5U start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.
  Theorem Yg5W input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMO rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YfNY input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=YaY s(n2w(YMO rev))).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfIr rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5V start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQq.
Module QnG.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qar Qap Qaz Qdu.
Import Qnw SiteTracker QbM Qw4.
Import QwY QU1 QQa QhQ QT Qao Qam Qai Qnr QJ Qab QG QiS Qje QQ Qah Qac QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbM Qac Qai QJ QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qje Qjz QQ Qap Qdu QG QJ QT QU1 Qao Qam Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qje.
Import QfG.
Import Qkr.
Import QbM.
Import QT QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam Qac QaF Qaz Qap Qcp QbT Qa6 QDC Qub QbW Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qah Qar Qkt Qa4 Qex Ql9 QbE QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qah Qab QF5 QxB Qai.
Import Q8V Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qar.
Import QCW.
Import Relations.
Import Qbq QCW Qai Qa4 FrameIterationWork Qex Qa3 Qac QaR QaH.
Import panSem.
Import Qbz Qar Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qam Qa6 Qmk.
Import Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork Qcp.
Import QzF Qos.
Import Qai Qap Qaz QT Qam QQ Qao Qa3 Qoa Qa6 Qac Qar Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QbE QcI Qbq Ql9.
Import finite_map alist.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBF QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC QBV Qtb QzD Qa4 QBy QBW QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QQ Qap Qaz QuX QbZ QiP Qab QbT.
Import FrameIterationWork.
Import QJ Qai Qar Qkr QbE Qem QRI QbQj QCW.
Import QbQk Qam Qbs QaF Ql9 QU2 Qub Qgz Qbz QAt QbW Qbb Qa6.
Import BBPc Ql9.
Import BBJump.
Import BBSwap.
Import QCW.
Import BBPc.
Import Qox QbQq Qgk.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg5X {F}(start x y u:state 64 F)pc:YbZ start x ->evaluate(YR,dec_clock x)=(None,y) ->y=Yks(dec_clock x)u pc -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') -> (forall ev rec,YaB(Ybj(YaX(dec_clock x))pc)ev rec ->Yae(Ybj(YaX(dec_clock x))pc)ev ->YH ev ->w2n rec+104<=w2n ev ->YdO(Ybj(YaX(dec_clock x))pc)u ev rec/\Yae u ev) ->YbZ start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0&rec0&tail&root&stack&L0&_&_&_&_&Buf0&_).
pose proof L0 as((V0&Cur0&_) &_& (e&c&E&C&Fe&Low&G&_)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk&Bu).
apply(Yg4r start(dec_clock x)y(Yg4q start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V&Cu&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu&_) &_) &_).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.
  Definition Yg5Y {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Definition Yg5Z {F}(start:state 64 F)lower:=Yg5Q start lower/\Yg5Y start lower.
Theorem Yg5a input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5Z start lower ->Yg5S start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YMO rev ->YbZ start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(Yg5X start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(Yg5W input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End QnG.
Module QbQr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QZ Qaa Qff Qak QbD Qaq QaU Qac QeU QaF Qbn Qaj Qbb Qa6.
Import SourceSemantics.
Import QaZ Qff.
Import QDC Qkt Qbz QPj QjT Qbq QG QaR Qa4 QRI Qwf QgH QuN QC7 QbD QOA.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import QHJ QNz Qdu Qkj Qfs Qwi Qxe QGa QBj QN QT QU Qaa QZ Qao QQ QbE Qbu Qar Qa6 Ql9 Qgz Qub QbW QdS Qbb Qa3 Qard QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qq0.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG QaH Qa4 QaR.
Import QaF Qff FrameIterationWork Qbd QeU.
Import Qbq Qcu Qeg.
Import Q0J QbCU QbCY QiH QbCX Qgk Qq0 QaU QbD Q9c QbCP Qao QbE QgH QbCe QBj QGK Qsa QdS Qo7 QbCk Qi7 QaZ QuN QHJ QC7 Qard Qbu Qem.
Import QeL SiteTracker.
Import Qmp Qrl QbDO QTJ Qzn Q1V QGa Qo3 QAt Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qaq QaT QG QZ QU Qaa Qac Qak Qaj Qhf Qar QbY Qab Qau Qfw Qa8 Qbb QhK.
Import list.
Import alist.
Import QbDS QV5 Ql8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5b {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function YX8 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y/\YjC e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDJ e x z ev rec D Bx))).
refine((YBB body e Q T _(YpZ _ _ Q T YX8 _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Import QGK Qsa QdS QGa.
Lemma Yg5c {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOR e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaB e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YOR,e)=(o,y) ->YaZ o ->YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yg5b start e y YOR YfNb ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YfNn e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.
  Theorem Yg5d input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfNv input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 62)).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YOR FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YOR(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5c start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
  Lemma Yg5e {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function(YfO0 w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YN site w args ->YjC e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y/\YjC e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDJ e x z ev rec D Bx))).
refine((YBB body e Q T _(YpZ _ _ Q T(YfO0 w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfO0,YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkT body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma Yg5f {F}(start e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->YaB e ev rec ->evaluate(YH8,e)=(o,y) ->YaZ o ->YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yg5e start e y YH8(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfNz e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.
  Theorem Yg5g input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfOD input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YfO9 s t data _ z r M Fetch Call(fun x y E=>Ytt x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
destruct(Yg5f start e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(YeA s e ev rec MG Sx)Body Fl)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQr.
Module QbQs.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV QmJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QZ QfG QaH QJ QY Qa4 QaR Qab Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCP QbCU Qzn QbCY QiH QbE QbCX Qar Qbu Qgk.
Import HostMemory.
Import Qq0 QbD Qaq QgH QbCe QBj QGK Qsa QdS.
Import lemmas.
Import Qo7 QbCk Qi7 Qem.
Import QeL SiteTracker.
Import QbCr QbCq QfO Ql8 QbEQ QbCs QbER QbES QqB Qbd QaP QaH Qbs QeU QaF Qbn.
Import QaZ Qff.
Import QDC Qkt QPj QjT Qbq QaR Qa4 QRI Qwf QgH QuN QC7 QbD QOA.
Import FrameIterationWork Qex.
Import QHJ QNz Qdu Qkj Qfs Qwi Qxe Qa6 Ql9 Qgz Qub QbW Qa3 Qard Qq0 Q9c QBj QbCP QdS QbCe QGK Qsa Qao QbE Qbu Qcl Qrl QbDO QTJ Qzn Q1V QGa Qo3 QAt Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qaq QaT QG QZ QU Qaa Qac Qak Qaj Qhf Qar QbY Qab Qau Qfw Qa8 Qbb QhK QbDS QV5.
Import list.
Import alist.
Import extra.
Import Qnu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5h {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ywy e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR Ywy e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Ywy,e)=(o,y) ->YaZ o ->P y/\YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDJ e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YBB Ywy e Q T _(YpZ _ _ Q T YfTq _ M 5)M YfJd _ Ywy mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfTq,YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkT Ywy e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkT Ywy e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkT Ywy e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSw(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Vx(Ybt _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfJe in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfTp x z r Cx Body Fl)as ->.
destruct(YfTo x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yn in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YNS _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybt _ _ _)(Ybt _ _ _)L(Ybt _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:YjC e z ev rec)by(apply(Y7Y e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
Import QGK Qsa QdS QGa.
Lemma Yg5i {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start Ywy e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Ywy,e)=(o,y) ->YaZ o ->YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
refine(proj2(Yg5h start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg5j input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfU2 input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 94)).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Ywy FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Ywy(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5i start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQs.
Module QbQt.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV QmJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QfG QaH QJ QY Qa4 QaR Qab Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCP QbCU Qzn QbCY QiH QbE QbCX Qar Qgk.
Import HostMemory.
Import Qq0 QbD Qaq QgH QbCe QBj QGK Qsa QdS.
Import lemmas.
Import Qo7 QbCk Qi7 QuN QHJ QC7 Qard Qem.
Import QeL SiteTracker.
Import QbCq Qa4 Qae Qbn QT QU QaZ Qgn QfR QaM QQ Qrl Qbb.
Import ProtectedGlobal Qa2 Qaa.
Import QN Qak QaP Qad.
Import alignment.
Import QeL.
Import Qi7.
Import QiH Ql8 QbER QbES Qbd QaP QaH Qbs QeU QaF Qbn.
Import QaZ Qff.
Import QDC Qkt QPj QjT Qbq QaR Qa4 QRI Qwf QgH QuN QC7 QbD QOA QgP.
Import FrameIterationWork Qex.
Import QHJ QNz Qdu Qkj Qfs Qwi Qxe Qa6 Ql9 Qgz Qub QbW Qa3 Qard Qq0 Q9c QBj QbCP QdS QbCe QGK Qsa Qa2 Qao QbE QhK Qrl QbDO Qzn Q1V QGa Qo3 QAt Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq QaT QG QU Qaa Qac Qak Qaj Qhf Qan Qar QbY Qab Qau Qfw Qa8 Qbb QbDS QV5.
Import list.
Import alist.
Import extra.
Import Qan QCS QXL Qns.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5k {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR Ysn e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaB e ev rec ->Yae e ev ->YZ e ->evaluate(Ysn,e)=(o,y) ->YaZ o ->P y/\YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDJ e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YBB Ysn e Q T _(YpZ _ _ Q T YfNM _ M 5)M YfOG _ Ysn YfOe e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNM in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOf x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkT Ysn e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGu Look)as ->.
exact(Y6j(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOf x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkT Ysn e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO6 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRd _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkE 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOg x z args Ydc ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOH in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:YjC e y' ev rec)by(apply(Y7Y e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YSW Ysn e Q(strlit "stack_push")).
{ unfold YSW;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkT Ysn e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOi y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbK(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEj y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydc1(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOh(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YRo(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YSW Ysn e Q(strlit "pc_add")).
{ unfold YSW;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOf y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkT Ysn e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjs y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOd x z r Q Ysn e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Import QGK Qsa QdS QGa.
Lemma Yg5l {F}(start e y:state 64 F)ev rec o:panSem.code start=Yi ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB e ev rec ->Yae e ev ->YZ e ->Y5Q e ->evaluate(Ysn,e)=(o,y) ->YaZ o ->YjC e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yg5k start e y ev rec hp0 Yc1 Yc0(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg5m input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB s ev rec ->Yae s ev ->YZ s ->Y5Q s ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YfWX input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=YaY s(n2w 32)).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcZ s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfWT as(cost&R);pose proof YfWS as Fn.
pose proof(YGY _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlD _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Ysn FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKk en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Ysn(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzX en z _ _ _(fun x=>Yjo x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytt x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5l start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQt.
Module BBCopy.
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
Import Qg1 QkV Qb6 QbJ Qaw QdI QaH Qa4 FrameIterationWork.
Import Qvi QfF QaR Qbq QL3 QjT QNs Qka QR9 QtN Qcn Qci Qar Qrs Qp4 Qcm Qx1 QhN QhC Qej Qbm QSw QbP QaN QRv Qap Qaz QqX QfN Qxn Qaj Qd7 QaA QMy QzE Qdu Qbn Qbc QcZ Q3l QaJ QbD QgH QbOb QU.
Import Qnw Qhh Qm4 QaI Qaa QaU QbK QaG SiteTracker QbM QY QNj Qw4 Qc5.
Import QwY QU1 QQa QfZ Qag Qck Qcs Qcf Qk2 QhQ Qak Q3c Qyt QdZ QUa QZ QT Qd5 Qao Qam Ql2 Qai QdC Qnr Qdt Qaf QJ Qab Qcd QuL QN QG Qis QZ8 Qi0 Q9R QbMk Q0y Q6n Qb1 Qrj Qdg Qca QiS Qje QkG Qc1 Q1y QhA QQ Qah Qac Qaq Qvh QjX Qjr QmG Qjz QcQ.
Import Base.
Import SourceSemantics.
Import QTg QT QEd QU Qan Qah Q6Z Q9Q Qm2 QaE QQ QbM Qa9 QfO Qac Qai QdK Q4k Qaf Qaq QJ QbD QY QN Qdf QG Qay Qby Qak Q2Q Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcR QcF QcQ Qzv QcX Qaj.
Import Parameters.
Import extra.
Import QTp Q5M Qbj Qdt Qc1 Qvh Q1K Q33 QZT QRM QRD QcF Qcs QxB Qu2 QF5 QOq Qa6 Qaw.
Import Qlw Qdq QZ8 Qob QdK QbE5 QbB1 QbAy QAT Qd5 Qi0 Qys QfO QpC Qd2 Qav Qis QbB0 Qai QcE Qcd QuL QcQ Qb1 Qab QbM.
Import QiS SiteTracker.
Import Q6X Q3c Q1c QzE Qje Qaa Qjz QaG QQ Qk2 QdZ QbK QcV QaI QaV Qap Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Ql2 Qao Qag Qck Qam Qjr QZ Q9d Qm3 QbQg QQa.
Import list.
Import Q8B QfZ Qf2 QCy Qym QZj Q8p QbBU QbBV QbBX Q93 QbBh QAT Qys QrX Qko Qcf QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Ql2 Qnr Qnw Qol Qn3 Qjz Qlw Qis Qje QRv QkZ Q6X QdS Qg1 Qn6.
Import QfG Qt6 Qcd Qj2 QKf QaD QaA.
Import QsQ Qkr QaB QMp QMv QrA QdH QdD QMc Qzp Qwg QaK Qml QGK Qsa QUL QHZ Q3I Q3L QYb.
Import Q2o QbM QfF QbEM QUw QFi.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao QaG QlI QaH FrameIterationWork QJ Qab.
Import QmZ QaC Qdl Qbs QQ Qag ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam Qe7 QlM QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft QeU Qmr Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qnb Qej Qk1 QE8 QK7 Qqr QCs QuJ Qy1 QAc QaI QdZ Qck QqX Qcn QDU Qca Qbm QtN QLY Qcp QbT Qa6 QQ9 QDC Qvi Qhw Qub QbW Qwi Qa3 Qbz QfN Qd5 QNt QPj Qgz QjT Qe0 Qcm Qbq QG Qaf Qaw QaR Qah Qb6 Qar QLZ QSk Quv Q5w QDb Qkt QL3 Qa4 Qb1 QkL Qvh QV1 Qci QbN Qex QxS Q87 Qx2 QAk QgI QVQ QcR Qf3 Qih Qb7 QcE Qx4 QbED Qjs QoS QJg Qio Qy2 Q4N QlF QbJ QbEE QbEF QbEG QT5 QbEH QbEK QLW Qvt Qxe Ql9 Q2D QRw QbE QqC QaJ QbQA QmH QuV Q4a QXK QAU QoH QtI QbQP Q5O Qdw QbQh Qc1 Qai QlB QYd QEC.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Quq Qs2 QDa Qvi QcE QfF QAk Qlw Qdt Q33 QbQF QbQG Qb1 QbQH QtP QjT QkL QbQE QfS QgV QgW QmJ Qg6 Qpg QdP Qb8 Qb7 QbQi Qdq Qmy Qr1.
Import Q1K QfG Q0y Q2o QZT QcF Qc1 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdC Qrj QhA QOq QF5 Qye QxB Qxq Q0N Q95 QNQ QEB QNJ Qaq QTE Qm8 QlB QXK Qvh QFi Qai Qdg Qcs Qaf Qu2 QRD QRM Qag Qck QYd QEC.
Import QaG Qaj Q8V QmH Qgp Qam FrameIterationWork QbT Qex QaF Qcp Ql9 Qgz QbW QaH Qap Qaz Qao Qd5 Qar Qbd.
Import Qmb QCW Qdw.
Import Relations.
Import QrP QTd Qbq QCW Qai QcE QaJ Qcm QqC Qa4 FrameIterationWork QU QaG Qaa Qbu Qih Qex Qa3 QY Qac Q4a QZ QaR Qb6 QbJ Qmb Qyj Qyi QaH.
Import QtI QJg QDb Qb1 QfF QDa QCf Quv QbN.
Import panSem.
Import QQT Qbu Quv QCf Qbz Qar Qp4 QcQ Qej QtN Qao Qaa QZ Qa3 QaI Qab QNt Qcn.
Import lemmas.
Import QT QN QU Qke Qt7 QQ QMZ QJH QaZ QaY Qls Qt1 QdL.
Import asm.
Import QPI Qqb QeI QB2 Qm5 Qnv Qp5 Qbr Qqo Qbt Qpn Qmf QbQ Qap Qaz Qbf Qa1 Qax QeR Qam QaI QaN Qa6 Qmk Qta.
Import QiF QZ Qaa Qkb Qar QhT Qj4 QaO QfR.
Import alignment.
Import QsL Qck QE6 QjD Qtb Qcs Qvn Qcu.
Import QP8 QSx Qej QjZ QeY QaG Qds.
Import QLb QYo QE8 Q9u QXh QrA Qgj Qih FrameIterationWork Qcp.
Import Qyh QdE Qff QcG QfX QeU Qbn QaB Qbe QqO QFP QSd QT8 QBm QzF QuO Q9L Qsy QTA QbA Qmo Q7t QbA4 QR7 QbA2 QVc QSy QC5 QTD QbA3 QCc QBx QuM QdS QV4 Qos QUX QbA9 Qjh Q67.
Import QK6 Qsa Qai Qap Qaz QT QN Qqt QgP Qam QaY QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QeR QCe Qk4 QsO Qcx QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QSb QDb QbE QcI QXK Qbq Ql9 QkL QJg Qhw.
Import finite_map alist.
Import QN QT QJ Qaf QU QyL QaO QbI Qsy Qeb QPg Qcj QPa QG Qtw QAr QPO Qoz Qaq Qtb QlA QbL QPH QaB QZ Qet Qao QxG Qak QBF Qhh Qaj QbJ QQ QGG QRQ QbK Qcu QsL Qc5 QbA Qcs Qvn QFC QgG Qkt QU5 QjD QE6.
Import QdI Qbp QY Qa4 FrameIterationWork Qug.
Import Qon Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG Qar Q2G Qo8 QmU QjH QuK Qr8 Qi2 QbY QHx QAK Q4p QtV QsS Qe4 Qe5 QsP Qi5 QjK Q5o QTa QTu QpJ Qf4 Q6a Qkk Q5I Q6m QSV QUP Qak QbQ QYI Q7i QXa QoB.
Import Qa4 FrameIterationWork QvO Qzk QZ Qbf QaR QfR.
Import QA9 Qih Qa3 Qf0 Qhb Qyj QRC QbN Qb4 QpE Qtv Qmv QFR Qon Q6y Qb1 Qgz QYd QmD.
Import Qaq Qaf Qch Ql7 Qvw QaEw Qlo Qdg Qv2 ProtectedGlobal Qq4 QcQ QmR QA2 QkZ Qav.
Import QbA QY QaJ QYC QkC QiP Qd2 Q8g Qad Qax QN QU Qew Qqk Qa1 Qkb Qbw Qda Qbr QQ QT Qfx QaB QnL QgB QlK Qph Qkd QJ QpI QiN Qp3 QnQ QmP QmT Qdd Qap Qbt Qi6 QaA QeA Qet QhS Qpm.
Import alist.
Import panProps.
Import Qmc QqV Qpw QgE QcW QpF Qs7 Qs3 QfI QlK Qdx Qdb Qnn Qaj Qjf.
Import Qgb Qr6 QrV Qqg Qqj Qtn Qtq Quo Qts QtA Qs0 Qtx Qlv Qt4.
Import Qsh ProtectedGlobal QnU Qf8 Qa2.
Import Qtt QrW Qlg Qo4 Qq9 Qtd QrC QaM Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ Qbp Qan QlY Qcr QlJ Qps QcT Qah Qaw QbI Qm1 Qm6 QkC Qaq Qcj Qch Qg0 Qvw Ql7 Qtw QBV Qtb QkU Qbw Qv2 Qag QvV QzD QA2 QmR QaJ QfT Qa4 QBy QAE QbF QBW QCD QCY Qj4 QbL Qet Qwv QsC QaO Qc5 QlV Qmk QxU QeR QkB QB5 Qft QvT.
Import MessageFields Qkb.
Import QRi Qnc QG5 QyH.
Import QY8 Qaf Qav QbP QIS QaW QJk QG QdW Qb8 Qbg QP0 Qdg QaH QXB Qc9 QwU QT Qax QU Qaa QaA Qao QaB QN QQ QdF QaI QaN Qap Qaz Qhm Qa1 QaL QZ QoC Qe7 Qzj Qzo QuX Qc2 QgS Qbd Qek Qlk QbZ Qo6 QaeF Q1U QiP Qqx QcG QcR Qab QbT Qsb QaZ.
Import FrameIterationWork Qon.
Import QJ QY QbB Qbe Qzw Qai QaV Qar QmD Q5T Qci Qcm Qkr QHZ QkL QVj QU3 QOA QL8 Qzq QlQ QWg QRw QbE QkE QGv QGa QTd Qem Qbu Qcl QRI Qwf QlW QuM QNn QbQj Qvt QLW QEC QXK QFi QCW QYd.
Import QbQk QsQ QlF Qcn Q9N Q9O Qad Qae QfX QQI Qxe Q9Z QUL Qam QYY QuN Qb4M Qb4N Qgp QaQ Qb5 QeC QxP Qbs QsB QaF Ql9 QEL Qwg QbD5 QU2 QdU Qub Qhw Qgz QfB Qsf Qbz QAt Qe0 QbW Qma Qqr QM2 QM9 QME QO5 QuE Qeb Qbb QOI Qa6 Qom QaY QfD Q0W Q23 Q3a Qad1 QTY QCs.
Import BBPc QCR QCs Qwg Ql9.
Import QUw QEC Qci Qcm.
Import QoO QbQl Qxe.
Import BBJump QbQm QEL.
Import BBSwap QbQn.
Import QoU QbQo QCW Qgp QoX QbQp.
Import QoY BBPc.
Import Qox QbQq Qgk.
Import QnG QbQr QbQs QbQt QXL QkE QFi QGv Qcl QV5.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yzr(mem:YED)(ev:word 64):bool:= (w2n(Y8 mem ev 32)mod 32=?0) && (w2n(Y8 mem ev 64)<=?200000000).
Definition Yer {F}(s:state 64 F):=forall ev,YF s ev ->Yzr(memory s)ev=true.
Lemma Yvw {F}(s:state 64 F)ev:Yae s ev ->YZ s ->Yzr(memory s)ev=true ->Yl s ev 32=Word(Y8(memory s)ev 32) /\Yl s ev 64=Word(Y8(memory s)ev 64) /\ w2n(Y8(memory s)ev 64)<=200000000/\w2n(Y8(memory s)ev 32)mod 32=0/\w2n(Y8(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp&fp' &sp& (Hp&Fp' &Sp) & (_&_&_&FS&SE&_))C.
unfold Yae in Buf;cbv zeta in Buf;destruct Buf as(fp&Fp&Lo&Len&Fit).
unfold Yzr in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as<-.
split;[apply Ybt|split;[apply Ybt|split;[exact G|split;[exact A|lia]]]].
Qed.
  Definition Yg5n {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->~(w2n op=32/\Y5Q(dec_clock x)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YZ(dec_clock x) ->YbZ start y.
Definition Yg5o {F}(start:state 64 F)lower:=Yg5Q start lower/\Yg5n start lower.
Theorem Yg5p input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yg5o start lower ->Yg5Z start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,YaB a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V&Cu&_) &_& (e&c&E&C&_&Low&_)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YdO a u ev rec/\Yae u ev) ->YbZ start y)by exact(Yg5X start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(Yer(dec_clock x)) ->eval a Yaq=Some(ValWord(n2w(Y8k wide)))->YfTc wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0&rec0&_&_&_&L0&_&_&_&_&Buf0&_).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold Yzr in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ye2T;[exists(Y8(memory(dec_clock x))ev0 32);split;[apply Ybt|exact A]|exact G]]. }
destruct AS as(((AML&Pb) &Pw) &Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)))as[(Mem&Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite<-E in Fetch.
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvw a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5g input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvw a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5g input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvw a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5d input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvw a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5j input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32/\Y5Q(dec_clock x)))as[(E&Rd)|NK].
+unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(Yg5m input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.
  End BBCopy.
Module QbQu.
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
Import QN Qao Qb0 Qos QbE Qcn.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaK Qb8t Qjm QZ QDX QnO Qbu Qcy Qae QaC Qau Qaje.
Lemma YRL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yfj bs pl rows n bo arr tx log builder msg fence first s ->YLD s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L) &_).
destruct(YV8 s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma Yg5q {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YbG s msg ->YLD s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->Yfj bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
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
End QbQu.
Module QbQv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ QY Qa4 FrameIterationWork Qap Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q4y Qah Qcm Qbq Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa4.
Import QcI BBPc QoO QoY Qgp QCW QbQm QbQl QbQn QUw QbQo QLW Qaw Qai Qci.
  Theorem Yg5r input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> (YrZ(dec_clock x)y j ->YbZ start y) ->YbZ start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yg4v input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yg4z(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg58 false a u Ma Fetch Body La).
+exact(Yg58 true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg55 false a u Ma Fetch Body La).
+exact(Yg55 true a u Ma Fetch Body La).
- destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg5G input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymi start x Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfTZ a u Ma Arena F81 Body La).
- exact(Yg5O input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Yg5O input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Yss a b)by(exists ev';exact(conj Act Cell)).
exact(Yg5J a u b Ma Sa Fb Body La).
Qed.
Lemma Yg5s {F}(s t:state 64 F)j:YrZ s t j ->YfWg s t j.
Proof.
intros(((([Clean|([Clean|(pc&b&Pc&Fetch&Bad&N86&N87)] &No)] &_) &_) &_) &_);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YfSm).
{ intro I;apply No;exists pc,b;auto. }
unfold YfSm,YfWe in*;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbQv.
Module QbQw.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvx Qau Qae QmN QzJ Qb4f Qxr QPq QaK.
  Lemma Yg5t(prior all:list table_instance):exists selected,forall r,List.In r selected<->List.In r all/\Ygu prior(Yq r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(Ygu prior(Yq a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YTh lo prior/\ forall hp r,Yn s hp ->Ybi s hp r ->Ygu prior(Yq r) ->Yav(YcH x parent)r.
Lemma YMQ {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ forall r,List.In r L ->Yav(YcH x parent)r.
Proof.
intros(prior& (rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor&Apart).
destruct(Yg5t prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YxQ s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J&Reg).
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QbQw.
Module QbQx.
Import QbOP.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qau Qae QmN QzJ Qb4f Qxr QaK QbQw Qat.
Definition Yg5u {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior hp r b len c k,Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YTh lo prior/\Yn s hp/\Ybi s hp r/\ Ygu prior(Yq r) /\Yfyi s log address(Yq r) /\ YcH s parent b len/\ YV r c k/\w2n b<w2n c+k/\w2n c<w2n b+len.
Lemma Yg5v {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yke s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/Yg5u s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&Live&Floor).
destruct(classic(Yg5u s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(Yfyl s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs&Trim&Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YU;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0&Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End QbQx.
Module QbQy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qae QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE Qb4k QzJ QaQ Qb97 Qxr QbQw QmN Qb4g QU0 QdE QQ QaC QN Qab.
Local Opaque evaluate Yi.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcH x parent b len ->YGJ x tx log b len.
Proof.
intros(prior&Rm&Fl&Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.
Lemma Yg5w {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,x)=(None,ep) ->Yj en=Yj ep ->YJW x en log -> (forall b len,YcH en parent b len ->YcH x parent b len/\ exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior&Rm&Fl&Clear).
exists prior;split.
- apply(YKk ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(YeYE x ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YKk x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YKk w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YKk x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YerV e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old&owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YGJ x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf25 x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Ygu prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Yf27 en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End QbQy.
Module QbQz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qey QT QU QZ QPP QsL QbMC Qxh QcQ QQ Qbm Qaq SiteTracker Q48 Qao QN Qc2 QeL Qi7 Qyh Qac QrD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation body_finish:=(Yh guestFn_finish_child).
Lemma Yg5x {F}(en caller:state 64 F)popped off size:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size ->lreach body_finish en Yti caller ->Ya caller(strlit "out_start")off/\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yh guestFn_finish_child body]in At.
Ltac next_output_binding At v Read:=let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path&_)|(v&Read&Path)]; [discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as<-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFI st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFI st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>split;unfold Ya; [rewrite(Yjq(strlit "out_start")tail st _ _ eq_refl At) |rewrite(Yjq(strlit "out_size")tail st _ _ eq_refl At)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.
Theorem Yg5y {F}(en caller:state 64 F)popped off size parent rec:mapped caller ->YH parent ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size ->lreach body_finish en Yti caller -> (size=n2w 0 \/(Y2A parent rec caller/\Yeq(w2n rec)(globals caller) /\ forall len,Yl caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(Yg5x en caller popped off size Current Off Size At)as(O&Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp&Order&Req)];[now left|right].
destruct Comp as((mem&len&cap&fp&Mem&Len&Cap&Fp&Upper&Used&_) &_&Ev&_).
destruct Order as(fp' &sp&Fp' &_&Ceiling&Floor);rewrite Fp in Fp';injection Fp' as<-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(Ye4 caller parent 24 mem Ev(Ycn caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.
Theorem Yg5z {F}(en caller:state 64 F)q f args popped off size rec:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yl en popped 72=panSem.Word off ->Yl en popped 80=panSem.Word size -> (forall s,lreach body_finish en Yti s ->size=n2w 0 \/exists parent,YH parent/\Y2A parent rec s/\Yeq(w2n rec)(globals s) /\ forall len,Yl s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->lreach body_finish en q caller ->YN q f args ->bulk_f f=true ->YfUx caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YfUy f Bulk)as[->| ->].
{ exfalso;pose proof(Yf2 _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(Yfs2 _ _ _ _ At Here)as(s&Scope&Copy).
apply(Yfrv s caller q _ args rec(Ydb _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent&Record&Rest)].
- destruct(Yg5x en s popped off size Current Off Size Scope)as(_&Z).
exists size;split;[exact Z|now left].
- exact(Yg5y en s popped off size parent rec(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))Record Current Off Size Scope(or_intror Rest)).
Qed.
End QbQz.
Module QWb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QPP QRF QsL Qyh Qta QaG Qaa Qao Qbm QZ SiteTracker QbQz QJ QQ QT QN Qaq Qac Qbu Qcl Qc2 QuO QzF Qag ProtectedGlobal Qck.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg60 {F}(en u:state 64 F)q args rec parent:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=Y8(memory en)parent 24 in let off:=Y8(memory en)rec 72 in let size:=Y8(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en Yeo ds ->memory ds=memory en ->YF ds parent -> (arm=Yki \/arm=YlU) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en Yti s ->eval s(YlC 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yl s parent 24=Yl ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->YetS u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(Yfs0 en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg5x en s rec off size Cur(Ybt _ _ _) (Ybt _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))as Ms.
destruct(Yfru s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")Ynj arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(arm,ds) (Ydb _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yl s parent 24=panSem.Word base).
{ rewrite Same;unfold Yl;rewrite Mem;apply(Ybt en parent 24). }
pose proof(Ye4 s parent 24 base Es(Ycn s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
rewrite<-(n2w_w2n off)at 1;rewrite(Yo base(w2n off)Fit);lia.
Qed.
Import QaP QJ3 QbE.
Lemma Yg61 {F}(en:state 64 F)parent rec:holds(suspended_output parent rec)(memory en) ->Yae en parent ->0<w2n(Y8(memory en)rec 80) ->scratchStart<=w2n(Y8(memory en)parent 24) /\ w2n(Y8(memory en)parent 24)+w2n(Y8(memory en)rec 72)<dimword 64.
Proof.
intros(_&_&Requested)(fp&Fp&Low&Len&Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QWb.
Module QbR0.
Import Qh8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP SiteTracker QEN QsL QZ QN QT QU.
Open Scope N_scope.
Import QTK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc5 QP8 Qab QjM.
Lemma Yg62 {F}(e ds:state 64 F)rec parent previous kind msg:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yjk e rec parent previous kind msg ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e Yeo ds ->Yj ds=Yj(YfO e parent previous).
Proof.
intros Cur(Par&Prev&Tag&_)Other R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(YfsE _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsE _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFI sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yl e rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(Tp:a=ValWord parent)by(apply(YFI sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>set(entry:=sn)in*;assert(W:Ya entry(strlit "kind")kind/\Ya entry(strlit "parent")parent/\Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);destruct W as(K&Pp&Re);assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);pose proof(YdDM entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YFI _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate].
reflexivity.
Qed.
End QbR0.
Module QbR1.
Import Qh8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP SiteTracker QEN QsL QjD QZ QN QT Qsy QU.
Open Scope N_scope.
Import QTK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg63 {F}(e ds:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->lreach(Yh guestFn_finish_child)e Yeo ds ->FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(YfsE _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(YfsE _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y1F _ _ _ _ SetRec)as(_&Lrec);destruct(Y1F _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFI sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma Yg64 {F}(e:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->kind<>n2w 2 -> ~(exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds&w&R&Test&B).
cbn[eval]in Test;rewrite(Yg63 e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as<-;discriminate B.
Qed.
End QbR1.
Module Q4t.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP QtH QSi QTK SiteTracker QFg QeL QEN Qey QsL QjD QuO QzF Qmo QBm QC5 QZ Qao QaG Qaq Qej QeU QQ Qae QN QT QJ Qsy QU Qac Qab Qaj Qd2 Qag QaA QnA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg65:=match Yeo with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yg66:=match Yg65 with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Yg67:=match Yg66 with Seq _(Seq r _)=>r|_=>panLang.Skip end.
Example creation_set_retdata_shape:Yg67=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.
Definition Yg68 {F}(x u:state 64 F):= (exists a b c,evaluate(Yiw,x)=(None,a) /\evaluate(YWO,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\evaluate(YpE,c)=(None,u)) \/ (exists a y args body ls rt val z,evaluate(Ydm,x)=(None,a) /\evaluate(Yg67,a)=(None,y) /\ QJ.entry_call y(strlit "address_to_u256")args body ls rt/\ evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).
Lemma Yg69 {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg68(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(YfsF e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1F _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1F _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfs3 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs3 _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymy(strlit "parent")YcE eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfrz _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfry e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg68.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&Pa3&Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_& ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.
Import Qse QcZ Qbr.
  Definition Yg6A:=fold_left YaEv(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma Yg6B {F}:@read_env F Yg6A.
Proof. exact(Ypm YaEv(@read_env F)(@YaEw F)_ _ YhH). Qed.
Lemma Yg6C {F}(y z:state 64 F)args body ls rt val:code y=Yi ->QJ.entry_call y(strlit "address_to_u256")args body ls rt ->evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y/\globals z=globals y.
Proof.
intros C(vs&_&Look&_)Run;rewrite C in Look.
assert(A:Yg6A(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(Yg6B _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.
  Lemma Yg6D {F}(a y:state 64 F)(parent ew:word 64):code a=Yi ->YF a parent ->YH parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yg67,a)=(None,y) ->YfRh a y parent/\YOx a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YOx a y).
{ intros k I;refine(Yap k YfRv _(Yg67,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YfRz)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k YfRv Yg67));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydh4 en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.
  Definition Yg6E:=Eval vm_compute in call_closure 5000[] (Qcf.callees YcE).
Definition Yg6F f:=existsb(fun g=>bool_decide(g=f))Yg6E.
Lemma Yg6G {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(YcE,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yap _ Yg6F _(YcE,sn)C _ r mid E);vm_compute;reflexivity.
Qed.
    Theorem Yg6H {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yg8 u parent/\Yd8s u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg69 e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room&hp&Hp&Hpl).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg8 x parent)by(apply(Yfs6 mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrV x parent prev)by exact(YfSE mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6G sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSA x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
destruct(YfS7 x u parent Px W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydm _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6D a y parent ew(proj1 Ma)(YJj _ _ _ Ka Evx)Fr(YfS3 _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6C y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRh x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRn _ _ _ _(YfRl _ _ _ Pa)Wy a0 H0). }
assert(K:YOx x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfS2 _ _ _ Ka Ky k I). }
destruct(YfS7 x w parent Px W K)as(Pu&Wu).
exact(conj(YJj _ _ _ K Evx)(conj Pu Wu)).
Qed.
Theorem Yg6I {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yg8 e parent ->YrV e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yeo ds ->memory ds=memory e ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcE sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yg8 mid parent/\YrV mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yeo ds ->evaluate(Ydm,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Yg8 u parent/\Yd8s u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yfs7 e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
exact(Yg6H e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q4t.
Module QbR2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPP SiteTracker QFg QeL QEN Qey QsL QjD Qyh QuO QzF Qmo QZ Qao Qaq QN QT QJ Qsy QU.
Import QTK Qh8 Qab.
Import QSi Q4t QBm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg6J {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(Yiw,ds)=(None,a) /\evaluate(YWO,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\u=c/\q=YpE) \/ (exists a,evaluate(Ydm,ds)=(None,a) /\lreach(Yh guestFn_finish_child)e YuW a/\u=a/\q=YpE).
Lemma Yg6K {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ Yg6J e ds q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1F _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1F _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymy(strlit "kind")YcE eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yfrx sn mid gwz Test Message Create)as Same end.
destruct(Yfs3 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs3 _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yfrz _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfry e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg6J.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.
  Definition Yg6L {F}(x:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(Yiw,x)=(None,a) /\evaluate(YWO,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\u=c/\q=YpE) \/ (exists a,evaluate(Ydm,x)=(None,a) /\u=a/\q=Yg67).
Lemma Yg6M {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg6L(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(YfsF e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1F _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1F _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yfs3 _ _ _ _ SetRec)as(_&Krec).
destruct(Yfs3 _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymy(strlit "parent")YcE eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcE sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yeo d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yfrz _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yfry e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg6L.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QbR2.
Module QbR3.
Import QWb QTK QRF.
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
Import QN Qao QQ QaP Qb0 Qos QqO QbE QzT QAc Qas QbOU QZ QT Q97 QP8 Qc5 QLb QeC QfB QX4 Qcn QsB Qds Qb2.
Import QbR0 QbR1 Qh8 SiteTracker QSi QtH Qej QaG Qaq Qmo Qjm Qac QU QDX QeU.
Import Qae QsL QuO QbR2 QC5 QbEg QSy Qq0 QaU Qb5g QJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg6N {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->Ya7 s child rec ->Yjk s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YWm s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->Yae s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcF s parent previous ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first ->Yvl s parent fence -> (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "memcpy")args ->YetS t args) /\ (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "stack_push")args ->YF t parent/\Yg8 t parent/\Yd8s t parent) /\ (forall q t args body ls rt r z,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev&Cur& (ew&Empty) &PS).
pose proof Link as(Par&_&Tag&_).
assert(Word:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Yg8 s parent).
{ destruct PS as(b&sp&cap&fp&top&_&_&_&_&_&_&_&S&T&H&I&J).
destruct Saved as(b' &sp' &cap' &A&B&D&E&F1&F2&F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:YrV s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(R:YH child/\YqK s child).
{ destruct Joint as(_& (ev&rc&a&b&Fc&_&_& (V&_) & (h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&Rows) &L) &_).
unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
destruct(YV8 s h bound child msg old fresh warm a b _ W Group Rows L)as(_&TA&TB).
split;[exact Fc|right;exists h,a,b;split;[unfold Yfs in*;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(YfsM s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yh guestFn_finish_child)s Yeo ds ->memory ds=memory s ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Yg62 s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YVm s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Ds))as Mu.
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Y9y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(Yfyz head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv&_&Fields).
destruct(proj1(proj1 Gv))as(h&_&_&_&Ptr&_&Hi&_).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(Yg60 s t q args rec parent M Cur Par Fr(Yg61 s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(YfsJ s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match Yfs8 s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with|or_introl Bad=>False_rect _(Yg64 s rec kind Cur Tag Kind Bad) |or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(Yg6K s t q args Reach Here)as[Bad|(ds&Ds&Mem&Act&Keys&Prefix)].
{ exact(False_rect _(Yg64 s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Ds))as Md.
assert(Keep:YF t parent/\parent_fields ds t parent).
{ destruct Prefix as[(a&b&c&Ea&Eb&Ec& -> &_)|(a&Ea&_& -> &_)].
- assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YI _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys Yiw _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys YoR _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YJj _ _ _ Ka Ed)as Ae.
exact(conj(YJj _ _ _ Kc Ae)(YfRm _ _ _ _(Roll ds a Ds Mem Ed Keys Ea) (YfRp a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YJj _ _ _(pre_keys Ydm _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed) (proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et&Ft).
assert(Zero:Yl t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yl;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Reach))as Mt.
destruct(YfVA t args body ls rt(proj1 Mt)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock t))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkE 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+assert(nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YUG en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End QbR3.
Module Q7R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QbK QZ QfG QaG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qex Qam Qcu QaU QjJ QcB Qbs Qae Qad Q2I QQ2 QcF Q6I Q9o Qb5c Q90 Qpl Qake Qakd QUm QyK Qko QbL QdK QbK Qjh.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yg6O(call z:state 64 F)ev len cap rv:mapped call ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->reg call ->exists dst,Yl z ev 144=Word dst/\Yl z ev 216=Word len/\ Yetp bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\ reg z/\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yq3 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Ydf4 call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(YdeL call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=YdeH hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,YdeH,Yab;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(Yets call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(Yhr call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.
Definition Yg6P(call:state 64 F)ev:=Yl call ev 216=Word(n2w 0) \/exists dst cap,Yl call ev 144=Word dst/\Yl call ev 216=Word cap/\ Yetp bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Lemma Yg6Q(call:state 64 F)ev(len cap:word 64):mapped call ->YF call ev ->YH ev ->Yg6P call ev ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybb(strlit "ev")144)=Some(ValWord dst) /\ Yetp bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst&saved&D&C&A)]Read NZ Fits.
- rewrite(QSy.YUG call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
- rewrite(QSy.YUG call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as<-;exists dst;split;[exact(QSy.YUG call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.
Theorem Yg6R(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybb(strlit "ev")144)=Some(ValWord dst) /\ Yetp bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty&Empty)Enter call Reuse Run Flow.
pose proof(YEV x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:YoE(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QyK.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfD val Shape)as(len& ->).
destruct(YcN x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yq3 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y9F call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(YetN _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YDN call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(Yetr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(Yg6O call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)as(dst&_&_&_&Result);exact Result.
Qed.
End Retdata.
End Q7R.
Module QbR4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQo QcB Qkq QQ Qae QJ Qab QU Qbs QT Qad.
Open Scope N_scope.
Import Qb8y Qb8x Qq1 Qbn.
Theorem Yg6S {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>YbE st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 -> (forall en fin hp ret,reached YET s(Yh guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yy ->Yn s hp ->Yf1e s en hp ->reg en ->evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->reg fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YET,s)=(r,t) ->YaZ r ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf1Z s t err(proj1 M)Run). }
2:{ exfalso;refine(YdNc _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf1g s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(Yhr s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt&W).
split;[exact(Ygz fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QbR4.
Module QbR5.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import QsL QE6 Qtb QJ Qcu Q9B Qaj Qzs.
Theorem Yg6T {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->evaluate(Yh guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->exists n(x u:state 64 F),Yl s child 128=panSem.Word n/\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536/\Ya x(strlit "n")n/\code x=code s/\memaddrs x=memaddrs s/\Yx x=Yx s/\Yx u=Yx t/\reached(Yh guestFn_create_finish)s YcRJ x/\evaluate(YcRJ,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval&z&ReadCode&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval&u&Read&Checks& ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(YcRH p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yh guestFn_create_finish)s YcRJ x).
{ pose proof(reached_root(Yh guestFn_create_finish)s)as P.
destruct(YbO2 _ _ _ _ _ _ _ _ _ P Run)as(v&end1&V1&P1&E1&_);rewrite ReadCode in V1;injection V1 as<-;rewrite Body in E1;injection E1 as<-.
destruct(YbO2 _ _ _ _ _ _ _ _ _ P1 Body)as(v&end2&V2&P2&E2&_);rewrite Read in V2;injection V2 as<-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(YcRI a b st u ret eq_refl Checks)as G;pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run a b st st G))as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(YcRI a b x u ret eq_refl Later)as G2;exact(reached_child _ _ _ _ _ _ P3(seq_right_run a b x x G2))end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn[evaluate_body]in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Later.
cbn[evaluate_body eval]in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn[ValWord word_cmp]in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64))with 65536 in Later.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _))in Later;cbn[evaluate_body eval]in Later;destruct(FLOOKUP _ _)in Later;try destruct(_&&_)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip)in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);exact(YmE _ _ _ _(QU.Ybg st _ _(n2w 128)K)Read)end.
Qed.
End QbR5.
Module QbR6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qao Qad Qbs Qae QJ QQ QG QN QT QbA QF5 Qv5 QPL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yg6U {F}(x t:state 64 F)f args body ls rt r frame hp:let call:=set_locals ls(dec_clock x)in mapped x ->YF x frame ->YH frame ->Yp2 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->Yn call hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame call t hp hp/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhE body call a(proj1 M)(YTt x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End QbR6.
Module QbR7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qavs QaG Qao QPL QcB Qbs Qae QJ QQ QG QT QN Qbw QdK Qak QaU QdZ Qa2 ProtectedGlobal Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yg6V f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".
Theorem Yg6W {F}(s t:state 64 F)f args p ls rt child r:mapped s ->Yg6V f ->QJ.entry_call s f args p ls rt ->YH child ->YF s child ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yah r ->forall h,Yn en h ->w2n h<=w2n Yy ->alignment.aligned 3 h ->table_heap_frame en t h h/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcN s t f args p ls rt r(proj1 M)ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:Yeo4 p=true/\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YDN en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDN en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
apply(Yayd en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(err&_&Err& ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YDN en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDN en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yaye en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G&Words);unfold Yeo4 in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbN k _(YbK k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yn;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End QbR7.
Module QbR8.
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
Import Qab QJ QbD Qdu Qbn QaU.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
  Lemma Yg6X(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" -> (forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z) ->Yej root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaZ r ->P t.
Proof.
intros Tg Fn Hp s r t At Live Tag E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag' exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B I)as Before;injection E as<- <-;match goal with|-P ?z=>exact(same u z eq_refl Before)end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as<- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as<- <-;contradiction].
apply andb_true_iff in V as(V1&V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
*eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
*match goal with|-P ?z=>exact(same u z eq_refl Before)end.
+injection E as<- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Tag Enter B Flow)as Before.
match goal with|-P ?z=>exact(same u z eq_refl Before)end.
Qed.
End Handled.
End QbR8.
