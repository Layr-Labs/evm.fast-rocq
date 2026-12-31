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
Module QbPf.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qay Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import QcJ QbC Qez QbA Qck QhH Qay.
Import alignment.
Import QbPO Qao8 Qhf.
Theorem Yg13 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->Yjb start s ->Yjb start t.
Proof.
intros M G addr FitKey Addr Run Own;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,YcJ addr(record_key_size row)a ->exists b len,YdC(Ybz bs pl rows n log bo arr builder tx)tx b len/\YA b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yt9 start fin t Exit).
exact(Yg0m start en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body(Yt9 start s en Entry Own)).
Qed.
End QbPf.
Module QbPg.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J QhH Qck Qay QDg QbPe QbPf Qao8 Qhf Qanw.
Lemma Yg14 {F}(start s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yjb start s ->Yjb start t.
Proof.
intros Same D B(Live&O);injection Same as Mem G;split.
- apply(YdrS start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Yds4 s t);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-D|unfold Yj in*;now rewrite Mem in V].
+exact O.
Qed.
Import QeM.
Theorem Yg15 {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder ret:let buf:=YD bs in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yjb start s ->Yjb start t.
Proof.
intros buf M G Buf Lo Floor Run Own.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(Yg14 start s t Data Dom Byte Own).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(Yg14 start s en Before De Be Own)as Oe.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y6M entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;pose proof(Yg12 start entry z bs pl rows n bo arr tx log builder Ge0 Lo Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(Yt9 start en entry eq_refl Oe))as Oz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(Yg13 start u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write(Yt9 start z u eq_refl Oz))as Om.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yg14 start mid t All);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Om].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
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
Import QDk Qau Qa7 Qar Qa0 Qde QaT Qbk QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg Qat3 QaP QG QcA QasT QbT QF9 QauR Qat Qauv Qju QeJ QfN Qdr Qav5 Qauj Qauu Q4D Qate QKS QT0 Qauw Qatf Qaup.
Theorem Yg16 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones frame f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymj u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxc u bs pl rows n bo arr tx log builder key 20) -> (forall a,cells frame a ->exists base len,YcI segments records zones base len/\YA base len a) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye50)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QF9.YOU)by(cbn[QF9.YOU map List.In]in*;tauto).
pose proof(Ye6p f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCK en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCL en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCM en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCN en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
assert(EntryDir:Ye8D u frame).
{ refine(YeC7 u hp directory key segments(YMf records zones)frame bs pl rows n bo arr tx log builder old fresh(Ye8I u hp directory segments records zones Dir)A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right)base len Sg)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj1(Ye9d _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj2(Ye9d _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8D x frame)by(intros x Here;exact(YeBj cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeBc false)x ->Ye8B x frame)by(intros x Here;apply Ye8E;exact(YeBj cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeBr start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run).
intros x Here;exact(YeC3 cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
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
Import QDk Qau Qa7 Qar Qae Qa0 Qde QaT Qbk QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg QaP QbH Qfa Qag Qcr Qcg QG Qfm QcA QuJ Qav Qa8 QasT QatF QbT QauR Qat Qauv Qju QeJ QfN Qdr Qav5 QKS QT0 QbPh QnX.
Theorem Yg17 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymj u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxc u bs pl rows n bo arr tx log builder key 20) ->exists stop,Yn z stop/\w2n hp<=w2n stop<=w2n Yy/\ FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\ FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\ forall base len a,YcI segments records zones base len ->YA base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye50)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Safe:check_marks[]cmd=true/\Yg2 cmd=true/\excludes_site YmN YmT cmd=true/\ keeps_key(strlit "bs")Ydu cmd=true/\keeps_key(strlit "ws")Ynm cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Ws).
destruct(YhV cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound))))Run)as(stop&Ptr&Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(Yap _ _(proj1 decoder_keeps_ws)(cmd,u)C Ws _ _ Run)|split;[exact(Yap _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=Y8C(YA q len)(memory u)).
refine(Yg16 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End QbPi.
Module QbPj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QQ QG QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg QaP QG QcA QbT QauR Qat Qauv Qju QeJ QfN Qdr Qav5 QKS QT0 QbPh QbPi QbPa Qhf.
Theorem Yg18 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymj u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxc u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->YcI segments records zones(n2w 88)(w2n bs+80-88) ->Yjb start u ->Yjb start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(Yg17 start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop&Ptr&Grow&Ws&B&Keep).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg0y start u z hp stop bs old fresh _(YcI segments records zones) (proj1 Dir)Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End QbPj.
Module QbPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QQ QG QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qarv QOS Qeg QaP QG QcA QbT QauR Qat Qauv Qju QfN Qdr Qav5 QKS QT0 QbPh QbPi Qhf QbPj QVz Qeo.
Theorem Yg19 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcV u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ymj u hp bs pl rows n bo arr tx log builder segments records zones -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxc u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->YwS directory records zones floor ->Yjb start u ->Yjb start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(YeYM u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory&Prefix).
refine(Yg18 start en b u z bs pl rows n bo arr tx log builder hp directory(YeYK segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old&fresh&Bl&Tx&Group&Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p&n0&Part&Lo&Hi) &Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End QbPk.
Module QbPl.
Import Qat.
Import Base.
Import words.
Import panSem.
Import Qbh Qau QaT QbA.
Lemma Yg1A {F}(s:state 64 F)bs specs items:List.Forall2(YaU s bs)specs items ->List.NoDup(map Yq items) ->forall x y,List.In x specs ->List.In y specs ->x<>y ->exists r q,List.In r items/\List.In q items/\YaU s bs x r/\YaU s bs y q/\Yq r<>Yq q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(QbA.Ybo s bs more rest y Rows Y)as(pre&q&post&Eq&By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(QbA.Ybo s bs more rest x Rows X)as(pre&r&post&Eq&Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite<-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r&q&Ir&Iq&Bx&By&Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.
Open Scope N_scope.
End QbPl.
Module QbPm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaK Qab QaL Qau.
Open Scope N_scope.
Import Qoq QZ Qfj Qa7 QaT Qbh Qbk Qca.
Import alignment.
Import QT Qha Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qcv Qbh QbPl.
Lemma Yg1B {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:List.Forall2(YaU s bs)specs items ->List.NoDup(map Yq items) ->Yd1 s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->Yj s bs(record_offset row)=Word(Yq item) ->Yao s bs(record_offset spec)(Yq peer) ->Ybj s hp peer ->List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_&Bind)Ready.
destruct(Yg1A s bs specs items Rows ND row spec Ir Is Ne)as(x&y&Ix&Iy& ((_&X) &_) & ((_&Y) &_) &Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y6n s hp owns items Group)as(G&_).
assert(E:peer=y)by(apply(Ya8 s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End QbPm.
Module QbPn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaK Qab Qan QaL Qau.
Open Scope N_scope.
Import Qoq QZ QU Qfj Qa7 Qar Qaa Qhf QaT QbPK Qbk Qca Qck Qae.
Import alignment.
Import QT QQ Qha Qaa QU Qar Qag QnX Qgb Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbC QcJ QbA QDk QbPm QG Qaf QJ.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yg1C {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:let owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx in mapped start ->reached QG.entry_call start union_body s ->Ya2 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->record_offset br<>32 ->record_offset br<>72 ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Yjb start s ->Yjb start t.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:Yd1 s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yq old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybo s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybo s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye3p start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaJ]) ->br<>spec ->Yao s bs(record_offset spec)(Yq peer) ->Ybj s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(Yg1B s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaJ);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg0f start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yap _ _(proj1 decoder_keeps_ws) (union_body,s)(YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (union_body,s)(YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybz;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End QbPn.
Module QbPo.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QbA QaT Qbk Qck QZ QQ QG QJ Qaf Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFr QUW QWR QVW QbPn Qao8 Qhf.
Theorem Yg1D {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:mapped initial ->reached QG.entry_call initial(YON off)s ->List.In off[24;8;40;16;48] ->Ya2 s bs pl rows n bo arr tx log builder ->evaluate(YON off,s)=(None,t) ->Yjb initial s ->Yjb initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeFm off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybo s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybo s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPe s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yq target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yq source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
apply(Yt9 initial end_ t Exit).
apply(Yg1C initial en end_ bs pl rows n bo arr tx log builder br tr(Yq target) (Yq source)val M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(Yt9 initial s en Entry Own).
Qed.
End QbPo.
Module QbPp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 QaK Qa0 Qde QaT Qbk Qck QZ QQ QG QJ QY Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFr QUW QWR QL7 QVW QaD Qj0.
Local Abbreviation body:= (Yh guestFn_merge_tx_into_block).
Import QbPo Qao8 Qhf.
Theorem Yg1E {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:mapped initial ->reached QG.entry_call initial body s ->Ya2 s bs pl rows n bo arr tx log builder ->96<=w2n bs ->Yao s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yjb initial s ->Yjb initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaE p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YON off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);pose proof(Yg1D initial st mid bs pl rows n bo arr tx log builder off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;destruct(YeFn initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New&NewSlot&NewCount&K);clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:Yqh u)end.
{ exists tx,storage;destruct G as(h&old&fresh&_&_&_&_&_&_&T&_);exact(conj T(conj Slot Count)). }
exact(Yt9 initial _ t(Ye3v _ t rv Outer R)Own).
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
Import lemmas.
Import QDk Qau Qa7 QaK Qae Qa0 Qde QbA QaT Qbk Qck QZ QQ QG QJ Qaf QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS QOS.
Import SourceSemantics.
Import QXN QXT QjH QcQ Qai Qan QcR Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QYb QXU QcQ QW9 QVJ QVv Qew Qeg QbT QcA Qkb QEx Qai QUh QF9 QfA QZv Qat QUH QeP QZs QCx Qy0 QY0 QL7 QZt.
Import alignment.
Import Qxa QYS QZw QT0 QZx QPY Qcv Qcy QWW Qay Qdr QfN Qie Qeo Qju Qab.
Import QeW QbPd QbPg QbPk QbPp Qhf Qao8.
Theorem Yg1F input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(Yba,en)=(None,fin) ->Ya2 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yv2 en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)+80<=floor ->Yjb start en ->Yjb start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y19 en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YJ _ _ C _ _ B)as Cb.
destruct(YeAB b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybo en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yl b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YR8 en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y8Z en bo arr idx w W(YMr input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Yjb start y/\Ya2 y bs pl rows n bo arr tx log builder/\Yv2 y tx pins/\ YR8 y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact(Yt9 start en(Yl en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YGB Ybp b Q YcB).
{ intros x out r It Body Good Init.
pose proof Init as(_&Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeAn b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
refine(YNe YcB x Q Cx(fun _=>false)account_scan_writer(YeAC _ x Q Cx _)ltac:(intros q X;discriminate X)YcB ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay&Gu&Pu&Present&Cell&Current).
unfold YuC in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&AlignU&LimitU&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:Yjb start result/\exists top more rs zs,w2n h<=w2n top/\YpS h parts records zones more rs zs/\ YcV result top directory more rs zs/\Ymj result top bs pl rows n bo arr tx log builder more rs zs/\ Ya2 result bs pl rows n bo arr tx log builder/\ Yrm result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFs tx cell pins a ->memory result a=memory u a) /\YLX u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMr input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
split;[exact(Yg15 start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(Yt9 start(Yl u)u eq_refl InitialReplay))|].
destruct(YeBP u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeB0 input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBF u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
split;[exact(Yg11 input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(Yt9 start(Yl u)u eq_refl InitialReplay))|].
destruct(YeCi input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YOU map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ysk).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Ysk List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxc u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeCz start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9S x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
*refine(Yg19 start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yab _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(Yt9 start(Yl u)u eq_refl InitialReplay));lia.
*refine(YeCQ start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yab _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay&top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact(Yt9 start result(Yl result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(Ye45 u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9F h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeD0 h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkH Ybp b Q outer_guard YcB Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM&Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Yqh mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(Yt9 start z fin Last).
refine(Yg1E start tail z bs pl rows n bo arr tx log builder tab val M(reached_trans _ _ _ _ _ _ ToMerge E)ltac:(change(Ya2(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)ltac:(lia)ltac:(change(Yao(Yl tail)tx 32 tab);rewrite EqTail;exact Slot32)ltac:(change(Yj(Yl tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(Yt9 start(Yl mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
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
Import Qoq QU Qfj Qa7 Qhf QaT Qbk Qca Qck.
Import alignment.
Import QT QQ Qha QU Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qez QbPO QbPP QbPR QjH QFV QcQ QbPS QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPT QbPG QbPU QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1G input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ya2 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Opt)as At.
apply(Yg0q start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yg0T input ctxt s0 k entry _ before D Root(reached_trans _ _ _ _ _ _ Opt Visit))as(nib&Now&Initial).
exact(Yg0s input ctxt s0 k before last nib v D(reached_trans _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End QbPr.
Module QbPs.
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
Import QDe QbB QaD QaS Qag Qte Qgb Qdd QJ QnX Qfn Qhf Qanx Qao8.
Theorem Yg1H {F} root(start owner s t:state 64 F)ret:mapped s ->reached root start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) -> (forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->lookup_code(code s)(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,rt)) ->reached root start(Yh guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yjb owner z) ->Yjb owner t.
Proof.
intros Map Site Run Optional.
rewrite YwG in Site,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&At&Get&Next&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yt9 owner z b eq_refl Z)as B.
pose proof B as((hp&ws&lo&hi&bs&storage&Hp&Hi&_) &_).
destruct(YaE(If Yri YgK panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(Yt9 owner u t Exit).
destruct(Yq3 _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yql _(Ytj(w2n hp))_(YbVl(w2n hp))YgK eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (YgK,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yap _ _(proj1 block_pointer_after_init) (YgK,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(YcaW b u hp Mb Hp Hi Call);lia).
apply(Yds5 owner b u hp Hp D WS BS W B).
exact(YdrW owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End QbPs.
Module QbPt.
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
Import Qoq QU Qfj Qa7 Qao8 Qhf QaT Qbk Qca Qck.
Import alignment.
Import QN QT QQ Qha QU Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qez QbPO QbPP QbPR QjH QFV QcQ QbPS QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPT QbPU QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QbPr QbPs.
Theorem Yg1I input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry(Yh guestFn_get_account)s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ya2 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
apply(Yg1H withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yg1G input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(Yt9 start s en eq_refl Own))end.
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
Import QaK Qab Qad QaL Qau.
Open Scope N_scope.
Import Qoq Qfj Qa7 Qar Qaa Qhf QbPJ QaT QbPK Qbk Qca Qck Qae.
Import alignment.
Import QT Qha Qaa Qar Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbA Qcv QaE Qiq QbPU.
Theorem Yg1J {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya2 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n log ->Yn s hp ->Yn t next ->w2n hp<=w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->Yyc s t hp log ->Yjb start s ->Yjb start t.
Proof.
intros(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Log Hp Next Span D Byte W B Journal((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&WsEnd&Ws&_&Bg&Fit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in Bg;injection Bg as<-. unfold Yn in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as<-;injection Old as<-;injection H as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaJ]) ->Yao s bs(record_offset spec)(Yq peer) ->Ybj s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybo s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y6n s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya8 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaJ index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yg0c row a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros row In a(b&len&Seg&Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_&Apart).
pose proof(Apart log YP b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YA in Cell;unfold YU in Dis;lia. }
apply(Yg0f start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(Yg0r s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(Yg0r s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QbPu.
Module QbPv.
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
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QOX Qsq QaT Qa0 QaP QaZX QbM QaZY Qa7 Qau QEx QdC Qho Qiq Qaao Qaap QkQ Qac QDu Qck QavH QbPu QbPO Qao8 Qhf QbA.
Theorem Yg1K {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya2 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yjb start s ->Yjb start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0e(Yh guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y4E s en).
{ intros k Mem;rewrite G;cbn[Yxu List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2X s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDA s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg1J start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_&_&_&_&_&_&Room&_).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(Yt9 start fin t Frame).
exact(Yg0m start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve ltac:(change(w2n key+20<=dimword 64);lia)(Yyk(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End QbPv.
Module QbPw.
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
Import Qoq QU Qfj Qa7 QaT Qbk Qca.
Import alignment.
Import QT QQ Qha QU Qa7.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qez QbPO Qax QSj QDu Qaav Qbf QbB QhD QaY QaD.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:Yd2o P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YE3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yl t=Yl s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAn(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd2u s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YaE(YE3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Yj6 _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma Yg1L s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaE(YAn(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&ClearRun&Rest).
destruct(Yd2t s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ ClearRun);exact A).
destruct(YaE(YAn(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(frame z t(Yj6 _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem Yg1M s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaE(YAn(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yh8 _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Yj6 _ _ _ _ End)).
destruct(Yq3 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd2t b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(frame fin z Exit(Yg1L en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QbPw.
Module QbPx.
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
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM QaNo QMd QaNp Qmc Q9r QaNr QOX Qsq QZ QaT QaP QaZX QbM QaZY Qa7 Qau QEx QdC Qho Qiq Qaao Qaap QDu Qaav Qaz Qck Qao8 Qhf QbPv Qaau QbOn QbPw QDg Q2g Qab Qanw Qat.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=Ya2 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w/\group s/\Yjb start s.
Local Lemma stable:Yd2o P.
Proof.
intros s t Mem G D B(St&Gr&Live&O);split;[exact(Yd2p bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(YdrS start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Yds4 s t);try now rewrite G.
+intros bs off tab _ _(Dom&Field);split;[now rewrite<-D|unfold Yj in*;now rewrite Mem in Field].
+exact O.
Qed.
Local Lemma put s t e1 e2 key val:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->evaluate(YE3 TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St&Gr&Own)E1 E2 Run.
split;[exact(Yd2s s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(YfzS s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_&_&_&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
assert(Dst:eval s(YE4 TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YDb;[exact Ts|exact Wr]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YE4 TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with|- Yjb _ ?fin=>fin end in exact(Yt9 start z fin eq_refl(Yg1K start en z bo arr idx w key val rv pl rows n builder M(Yd2p bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(Yt9 start s en eq_refl Own)))end.
Qed.
Theorem Yg1N s t key val ret:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->withdrawal_tables s bo arr idx w ->group s ->Yjb start s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Yjb start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YRh u z rv Mu(Yd2n _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(stable u z Mem G D B H). }
exact(proj2(proj2(Yg1M P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End QbPx.
Module QbPy.
Import QY Qat.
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
Import Qagg Qbf QaD QT Qaar QU QQ Qac QJ Qab Qfn Qbl QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagh QbOy QXP QbOl Qho QEx Qai QG Qb7 Qah Qiq QSj QDu QaM QhD.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPt QbOz QbPx Qao8 Qanx Qhf.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1O input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry credit_body s ->let layout:=ActiveLayout pl rows count builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd2g,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(reached_trans _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(reached_trans _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yg1I input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(reached_trans _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(Yt9 start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye65&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaE Y0F YXF b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdTc b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YXF u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUt _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxB st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YxB mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd2i st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTa b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yxu List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybl _ _ _ _ StoreRun))as Lmid.
destruct(YaE(YAn(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd2u mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Rb:Yjb start b)by exact(Yt9 start z b eq_refl Rz).
destruct Fm as(Gl&Older);assert(Hn:Yn mid(Yac hp(n2w 56)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:Yjb start mid).
{ apply(Yds5 start b mid hp H Dom Ws Bs0 Older Rb).
exact(YdrW start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(Yt9 start f t(eq_trans End(eq_trans Finish(eq_trans(Yj6 _ _ _ _ R)Exit)))).
exact(Yg1N start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(Yt9 start mid en Entry Rmid)K Val Ev).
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
Import QT QU Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QXP QbOl QEx Qai QG Qaf Qb7 Qaz Qiq QSj QDu.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOz QbP0 QhI QaN QaIo QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QbPy Qao8 Qhf QYG.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1P input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdraw_credit_call s ->let layout:=ActiveLayout pl envrows n builder in withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgW rows(n2w j)44) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(withdraw_credit_call,s)=(None,t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent Site)))).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybh s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAn;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- Yjb _ ?fin=>apply(Yt9 start z fin eq_refl)end.
exact(Yg1O input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(Yt9 start s en eq_refl Own)).
Qed.
End QbPz.
Module QbQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ SiteTracker QaP Qae Qc4 Qab QiY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qanx.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qany Qao1 QcK Qanz Qao0 Qao2 Qao9 Qhf Qao8.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Definition Yg1Q f:=bool_decide(f=strlit "create_ether" \/f=strlit "incorporate_tx_into_block").
Local Definition allowed f:=bool_decide(f=strlit "state_fresh_tx") ||returning_frame_reader 8 f||Yg1Q f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Lemma Yg1R {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->Yjb start s ->Yjb start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp&ws&lo&hi&bs&storage&Ptr&Bound&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact(conj Live Order).
lazymatch goal with|- Yjb _ ?fin=>apply(Yds5 start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);apply(YdrW start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all:try(unfold Yn in*;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(intros;reflexivity).
all:match goal with|- ?G=>idtac G end.
Qed.
End QbQ0.
Module QbQ1.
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
Import QXP QbOl QEx Qai QG Qb7 Qah QZ Qiq QDu.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOz QbP0 Qasl QhI QjU QaZ QaN QaIo QY QYG QbPz QbQ0 Qhf Qanw Qao8.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1S input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdrawal_iteration s ->let layout:=ActiveLayout pl envrows count builder in(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(withdrawal_iteration,s)=(None,t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YvJ _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvc s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YvJ _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YQe)=_=>set(b:=YQe)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Parent A2)))).
destruct(Ye67 _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya1 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(YgW rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:Yjb start en).
{ destruct(Yt9 start s b eq_refl Own)as(Lb&Ob);split.
- apply(YdrS start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(Yds4 b en);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-Dom|unfold Yj in*;now rewrite Mem in V].
+exact Ob. }
pose proof(Yg1P input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya1 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Yg1R start mid after _ _ Clear Mid)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply(Yt9 start z);[reflexivity|]. exact(Yt9 start last _ Exit(Yt9 start after last F Cl)).
Qed.
End QbQ1.
Module QbQ2.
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
Import QXP QbOl QEx Qai QG Qb7 Qiq QDu.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOz QbP0 QdB QaN QaIo QdM QY QYG QbQ1 Qao8 Qhf.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Theorem Yg1T input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->Yjb start s ->Yjb start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7u s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(reached_trans _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(Yg1S input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(Yt9 start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhZ(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhZ(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhZ(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End QbQ2.
Module QbQ3.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QEx QVJ QVv.
Open Scope N_scope.
Theorem Yg1U input ctxt s0 k entry p s bo arr idx w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->reached(Yh guestFn_process_withdrawals)entry p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y8Z s bo arr idx w Tables(YMr input ctxt s0 k entry p s D Root Site))as(Key&Above&_).
rewrite<-Key in Above.
destruct Tables as(hp&a&d&e&_&_&_&_&_&_&_&_&_&Ahead&_);lia.
Qed.
End QbQ3.
Module QZK.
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
Import QG QN QT QJ QQ Qac QaT Qc0 Qaz Qo4 Qab Qan QeM Qas Qai Qcj QiY.
Import words.
Import QN QT QJ QG QQ QaT Qab Qh8 QeM QaYQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcG Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycz s limit ->Ycz t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqe s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qao9 Qao8 Qhf.
Theorem Yg1V {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->Yjb start s ->Yjb start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y7 s).
{ refine(Yld fresh_tx_site start s Qc0.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with|- Yjb _ ?fin=>exact(Yt9 start z fin eq_refl(Yds8 start en z v Ms Arenas Exec(Yt9 start s en eq_refl Own)))end end.
Qed.
End QZK.
Module QbQ4.
Import QVv QVJ.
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
Import Qh8 Qhl.
Import lemmas.
Import QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qan QaNo QMd QaNp Qmc Q9r QaNr QOX QjB Qc0 Qai Qa8 Qaf QG Qaw Qsq Qaa QcD QeB QaT QaP QaZX QbM QaZY Qa7 Qau QEx QdC Qag Qho Qiq Qaao Qaap Qaat QZ QDu QaY QSj Qaau QhD QY Qo4.
Import SourceSemantics.
Import QlI Qasc Qb7 Qah.
Local Opaque guestAst Yi.
Import Qasd QGs Qbc QaD QqB.
Import QaD QhD Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qash Qasi Qasj Qask QaIo QaN.
Import alist.
Import Qasl Qasm QaZ QYr QdM QtZ QjB QeM Qfs QSx QZj QY2 QYG QXP QV2 Qew QbOl.
Import QIw QhQ Qat.
Import QKr Qog QY3 QYx Qdr QeJ Qeo Qju QOS Qay QbPq QbQ2 QbQ3 QZK Qao8 Qhf QbPG.
Theorem Yg1W input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_withdrawals)s ->YFl s bo arr idx ->withdrawal_inputs s pl rows n bs ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->YIr s bs pl rows n bo arr ->YcV s hp directory parts records zones ->Y4U s hp bs parts records zones ->YwS directory records zones floor ->w2n arr+128<=floor<=w2n hp ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n(YD bs)+64<=w2n arr+128 ->YcI parts records zones bs 80 ->YcI parts records zones cell 8 ->YcI parts records zones keybuf 64 ->YcI parts records zones(YD bs)52 ->Yjb start s ->Yjb start t.
Proof.
intros D start Out Site O(Pl&Bs&Low&Plend&Rlow&Rend&Rslot&Nslot)U P Run Wcell InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(YaE Qc0.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp&ws&lo&hi&base0&storage&Old&Layout) &Ord).
pose proof Layout as(_&_&Above&BefWs&_&Ws&Registry&Base0&_&_&Storage&_).
rewrite Wcell in Ws;injection Ws as<-. rewrite Bs in Base0;injection Base0 as<-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd&_).
assert(Front:w2n YG<=w2n cell)by lia.
pose proof(Yg1V start s mid M Base Fresh U P New Own)as NewReplay.
destruct(Yfzr start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w&suffix&stop&W&Passive).
destruct(Ytq start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&Sk&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
{ intros off Bound;unfold Yj;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yh8 _ _ _ _ New);exact Pl).
assert(At:reached(Yh guestFn_process_withdrawals)s(match Yh guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfQ(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached(Yh guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBG mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(We:YfzY suffix stop en bo arr idx w).
{ apply(Yfzp suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(Ye6A input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaE withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite<-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6A input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YeDV start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydu Qc0.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YE5 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeBF mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yfze b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y62 bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(Complete:Yfze en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg02 bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yh guestFn_process_withdrawals)s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)Ybt=Some(ValWord keybuf))by(rewrite(YeAL s en _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye46 en w suffix stop Source)as(pins&Offsets&Pin).
destruct(Yg0T input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite)as(nib&Nib&Nib0).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Nib0).
pose proof(Yg1U input ctxt s0 k s _ b bo arr idx w D(reached_trans _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:Yjb start en).
{ refine(Yg1T input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(Yt9 start mid b eq_refl NewReplay)).
- now rewrite<-Eq.
- unfold b;apply YaT. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YD(w_bs w))).
{ destruct(Y8Z en bo arr idx w(proj1 We) (YMr input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(_&K&_);exact K. }
pose proof(Yg1F input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor D(reached_trans _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(Yt9 start x);[reflexivity|].
exact(Yt9 start fin x(Yj6 _ _ _ _ Done)After).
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
Import QG QN QT QJ Qaf Qaq SiteTracker QaP Qc4 Qab QiY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation decode:=(Yh guestFn_decode_transaction).
Import Qany Qao1 QcK Qanz Qao2 Qao9 Qbw.
Local Abbreviation fresh:=(Yh guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yh guestFn_track_ancestor_access).
Import QU QaV QdR QqP Qab.
Import extra.
Import finite_map.
Example withdrawal_unique_call:YeI(QdR.invokes_name(strlit "process_withdrawals"))QG.entry_call=[YiG].
Proof. vm_compute;reflexivity. Qed.
Theorem Yg1X {F}(start caller:state 64 F)site args body ls rt pl:code start=Yi ->reached QG.entry_call start site caller ->YN site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->Ya caller(strlit "pl")pl ->site=YiG/\args=[Var Local(strlit "pl")] /\body=Yh guestFn_process_withdrawals/\ Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:QdR.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_& <-). destruct Enter as(vs&Args&Found&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
rewrite(YJ _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Found)as(m&E&Arg& ->);injection E as<-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End QbQ5.
Module Qss.
Import QcK Qdr QlA QqC QeM QaP.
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
Import QN QT QJ QQ QG Qai Qaw QqP QY Qah Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QSx Qfs QEx.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import Qvb QYN QUI QbQ4 Qao8 Qhf.
Import QbQ5 Qpc QdL Qb2 Qaq SiteTracker.
Definition YW4 f:=Y8b f&&negb(bool_decide(f=strlit "process_withdrawals")).
Theorem Yg1Y input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaO b -> (forall s ws,lreach YaO b YiG s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yjb start s ->YeXu s ws) ->YlG YaO b(Yjb start)YW4 ->YlG YaO b(Yjb start)Y8b.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YW4;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Here))as At.
assert(Is:site=YiG).
{ assert(Hit:QdR.invokes_name(strlit "process_withdrawals")site=true)by(destruct site;cbn[YN]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaV.Yc3 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(Yt9 start(Yl caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper&cell&lo&hi&base&row&Old&Layout) &_).
pose proof Layout as(_&_&_&_&_&Ws&_).
destruct(Supply caller cell Here Ws Pre)as(bo&arr&idx&pl&rows&n&bs&Journal& (Pl&Fields) &Index&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
destruct(Yg1X start caller YiG args body ls rt pl(proj1 M)At Calls Enter Pl)as(_&Args& -> &Arg).
destruct(YST YeXt YiG start caller 0 withdrawal_after_block_record M(Yab _ _ _ D)U P At(N.le_0_l _))as(b0&out&_&Out&_&CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(YbI _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:Qfs.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yl en=Yl caller)by(reflexivity).
pose proof(YuO caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp).
{ pose proof Fields as(_&PlBase&PlEnd&_).
pose proof(proj1 Block)as(base1&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_&_&Top).
lia. }
pose proof(Ye9l caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(Ye9k caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(Yt9 start z(Yl z)eq_refl).
exact(Yg1W input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg(Yt9 start caller en Same Pre)).
Qed.
End Qss.
Module QbQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf SiteTracker Qab Qb2 QqP Qdz QdT QeO QeN Qex Qbl Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRI:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yg1Z {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s YiG caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiG caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yf0 withdraw_name a s YiG caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Definition Yg1a {F} root(start s t:state 64 F):=exists en z v,reached root start sysbody en/\Yl en=Yl s/\ evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yl t=Yl z.
Lemma Yg1b {F} root(start s caller:state 64 F)args tail:let site:=Seq(panLang.Call(Some(None,None))YcRI args)tail in code start=Yi ->reached root start site s ->lreach site s YiG caller ->exists t,evaluate(panLang.Call(Some(None,None))YcRI args,s)=(None,t) /\Yg1a root start s t/\ locals t=locals s/\reached root start tail t/\lreach tail t YiG caller.
Proof.
intros site C At Path.
destruct(Yg1Z s caller(panLang.Call(Some(None,None))YcRI args)tail eq_refl Path)as(t&Run&Rest).
destruct(Ydi s t None YcRI args Run)as(body&ls&rt&v&z&Enter&Eval&Exit&Loc).
assert(Fn:FLOOKUP Yi YcRI=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End QbQ6.
Module QbQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf SiteTracker QQ Qab Qb2 QqP Qdz QdT QeO QeN Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRI:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yh guestFn_process_unchecked_system_transaction).
Import QcT QcY QbQ6.
Theorem Yg1c {F}(start b caller:state 64 F):mapped start ->reached QG.entry_call start YaO b ->lreach YaO b YiG caller ->exists a h v,evaluate(YjN,b)=(None,a) /\Yg1a QG.entry_call start b a/\locals a=locals b/\ reached QG.entry_call start Yoh a/\ reached QG.entry_call start Yjo h/\ memory h=memory a/\globals h=globals a/\memaddrs h=memaddrs a/\be h=be a/\ FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\ evaluate(YgE,h)=(None,v) /\Yg1a QG.entry_call start h v/\locals v=locals h/\ reached QG.entry_call start YhP v/\lreach YhP v YiG caller.
Proof.
intros M Outer Path.
destruct(Yg1b QG.entry_call start b caller Yk3 Yoh(proj1 M)Outer Path)as(a&Beacon&First&L&At&Rest).
destruct history_prefix_shape as(Shape&_&Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad&_)|(q&m&Edge&R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in*end.
destruct(Yg1Z u caller YCd Yjo eq_refl R)as(h&Hash&Later).
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&Byte&_).
pose proof(Ygj _(@YhD F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yjo h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply Yur;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yg1b QG.entry_call start h caller YctX YhP(proj1 M)HAt Later)as(v&History&Second&Lv&Last&Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeJ(strlit "pl")(YCd,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QbQ7.
Module QbQ8.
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
Import Qcb QUI QqP Qma QbX Qak QcT QU Qac QQ QG QN QT QJ Qai QeS Qev.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qvt QeN Qex SiteTracker.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation operand:= ([Var Local(strlit "pl")]).
Lemma Yg1d {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s YiG caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid YiG caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(Yf0 withdraw_name a s YiG caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Lemma Yg1e {F}(s caller:state 64 F)bo arr pl rows n bs cell:mapped s ->lreach YfA s YiG caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeXu caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq YiG(Seq panLang.Skip request_site)).
destruct(Yg1d s caller YHF(Seq panLang.Skip wsite)eq_refl R)as(u&Run&Rest).
destruct(Yg1d u caller panLang.Skip wsite eq_refl Rest)as(v&Sk&Last);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad&_)|[Left|(post&Do&Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
apply(YeXv caller bo arr pl rows n bs cell).
+exact(eq_trans(YeJ(strlit "pl")(YHF,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+exact(YeXw s caller bo arr pl rows n bs cell M Run State).
- pose proof(Yf0 withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.
Theorem Yg1f {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start(Seq Yen YfA)entry ->lreach(Seq Yen YfA)entry YiG caller ->Ya entry(strlit "pl")pl ->YbR entry bo arr pl rows n bs cell ->YeXu caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(Yg1d entry caller Yen YfA eq_refl R)as(fin&Run&Tail).
assert(Loop:reached QG.entry_call start Yen entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start YfA fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(Yg1e fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeJ(strlit "pl")(Yen,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(Ye9y start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QbQ8.
Module QbQ9.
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
Import Qcb QqC QUI Qvt QqP Qma QbX Qak QcT QU Qac QQ QG QN QT QJ Qai QeS Qev Qdr Qab Qdz QeO QdT Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QbQ8 QCW QeN SiteTracker.
Theorem Yg1g {F}(start s caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall en last v,reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start YhP s ->lreach YhP s YiG caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeXu caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg1d s caller panLang.Skip _ eq_refl R)as(u&SkipRun&Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
assert(Root1:reached QG.entry_call start(Seq Qc0.fresh_tx_call(Seq Yrv Yww))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(Yg1d s caller Qc0.fresh_tx_call(Seq Yrv Yww)eq_refl Ru)as(v&Fresh&Rv).
assert(Root2:reached QG.entry_call start(Seq Yrv Yww)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(Ye9z start s v 0 bo arr pl rows n bs cell M B U P(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(Yg1d v caller Yrv Yww eq_refl Rv)as(t&Anc&Rt).
assert(Root:reached QG.entry_call start Yww t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(YeXx v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in*.
pose proof(YeJ(strlit "pl")(Yrv,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "pl")(Qc0.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }
destruct(lreach_first _ _ _ _ Rt)as[(Bad&_)|(q&m&E&Next)];[discriminate Bad|].
change Yww with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)])) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yen YfA)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad&_)|(q&m&E2&Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yen YfA)entry)by(eapply reached_child;[eapply reached_child;[exact Root|apply Yur;exact E]|apply Yur;exact E2]).
assert(Loop:reached QG.entry_call start Yen entry)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(Yx4 t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yg1f start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QbQ9.
Module QbQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6j Qcb QG Qb2 Qai5 Qce QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4 QaoM.
Theorem Yg1h input ctxt s0 k b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeEi input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yfl start b b'(proj1 M)At At')as<-.
destruct(YdsY input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(Yfl start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmX input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YD bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yx4 first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QbQA.
Module QbQB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG QdT Qb2 Qdz Qag QQ Qah QJ QN QT Qac Qab QU Qaw Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QUI QbQ6 QbQ7 QbQ9 QbQA SiteTracker QqP QeO Qdz Qag QnX QbX.
Import Qak Qav Qae.
Theorem Yg1i input ctxt s0 k b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->lreach YaO b YiG caller ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall bo arr pl rows n bs cell t,evaluate(YjN,b)=(None,t) ->Yg1a YaO b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjo s ->evaluate(YgE,s)=(None,t) ->Yg1a QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) -> (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yag s ->evaluate(Yag,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) ->forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YeXu caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(Yg1c start b caller M Outer Path)as(a&h&v&RunBeacon& (first&end1&rv&First&Frame1&Run1&Exit1) &L1&At&HAt&Mem&Gl&Dom&Byte&Pl0&RunHistory& (second&end2&ret&Second&Frame2&Run2&Exit2) &L2&Last&Visit).
destruct(Yg1b YaO b b caller Yk3 Yoh(proj1 Mb)(reached_root _ _)Path)as(a' &LocalRun&Returned&_).
change(evaluate(YjN,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as<-.
pose proof Returned as(f&z&r&LocalFirst&_).
destruct(Yg1h input ctxt s0 k b f D Outer LocalFirst U P)as(bo&arr&pl&rows&n&bs&ws&Wb&Pl&Front&Before&Cb).
assert(Stable:keeps_key(strlit "ws")Ynm YaO=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Yaa _ _ _ _ Path))),Wb in Ws;injection Ws as<-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h0&key&log&owner&tab&Ha&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H,Ha;rewrite H in Ha,Alloc;injection Alloc as<-.
assert(Ch:YbR h bo arr pl rows n bs ws).
{ apply(Ye9w a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H ltac:(unfold Yn;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yg1g start v caller bo arr pl rows n bs ws M(Yab _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in*;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QbQB.
Module Qua.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2 QaP QJ SiteTracker QbX QG Qak QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc4 Qav Qaf QeN QT QaP QaN QahE QdL QqP Qai QEx QeO Qdz Qss QbQB QbQA QUI QbQ6 QdT Qag QnX Qhf Qpc Qcb Qak.
Definition Yg1j {F}(start b:state 64 F):= (forall bo arr pl rows n bs cell t,evaluate(YjN,b)=(None,t) ->Yg1a YaO b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjo s ->evaluate(YgE,s)=(None,t) ->Yg1a QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yag s ->evaluate(Yag,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell).
Definition Yg1k {F}(start:state 64 F):=forall b u,reached QG.entry_call start YaO b ->lreach YaO b YiG u ->exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YeXu u cell.
Theorem Yg1l input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> (forall b,reached QG.entry_call start YaO b ->Yg1j start b) ->Yg1k start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YJ _ _ C _ _ Outer)as Cb.
destruct(Yg1b YaO b b u Yk3 Yoh Cb(reached_root _ _)Path)as(a&LocalRun& (f&z&r&First&_) &_).
destruct(Yg1h input ctxt s0 k b f D Outer First U P)as(bo&arr&pl&rows&n&bs&ws&Wb&_).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb(eq_refl:keeps_key(strlit "ws")Ynm YaO=true)(Yaa _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(Yg1i input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.
Theorem Yg1m input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaO b ->Yg1k start ->YlG YaO b(Yjb start)YW4 ->YlG YaO b(Yjb start)Y8b.
Proof.
intros D start U P Outer Cats Other;apply(Yg1Y input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell&Name' &Cat);rewrite Name in Name';now injection Name' as<-.
Qed.
End Qua.
Module QbQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe0 QlD Qak Qaq QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QRJ Qa3 Qb4Q QlN QgP QYL.
Import FrameIterationWork QgD QtQ Qgi Qea QHV Qe0 QlD.
Lemma Yg1n {F}(origin s:state 64 F)ev rec site f args cost:YsD f=Some cost ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->forall p ls rt r z,YRY origin s ev rec/\Yd9 origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->YRY origin z ev rec/\Yd9 origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live&Watch)Entry Body Good.
split;[exact(YeqQ origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe&Other);rewrite<-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(Ydyg ev rec a Gap Observe)as Away.
pose proof Entry as(vs&Args&Look&_);set(en:=set_locals ls(dec_clock s))in*.
unfold YsD in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHV.YGf Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YDF en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp v Ev Read Body)as(_&_&Cells).
exact(Cells a(YUD ev a 16 Away Roof ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YQF en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(Yxb en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold YaxQ in Away;lia.
Qed.
End QbQC.
Module Q8S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak QaU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qdu Qau QRJ Qa3 Qb4Q QlN QgP Qb4Y QYL Qnh.
Import QHV.
Import QbQC QlQ Qgi QtQ QbZ QYo Qtn Qbv QyS FrameIterationWork Qbr.
Lemma Yg1o {F}(s:state 64 F)ev rec f args cost p ls rt r z:YsD f=Some cost ->mapped s ->YH ev ->YE s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yu8 s ev rec ->Yu8 z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*;unfold YsD in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHV.YGf Look)as ->.
exact(Ydyd en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yo by lia;lia).
destruct Bank as(base&cap&top&B&C&T&Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.
Lemma Yg1p {F}(s t:state 64 F)ev rec(b:word 8):mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ybk s ev 16<YuE(w2w b) ->eval s Yar=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Fetch Run;apply(Y7v s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=YaY s(w2w b))in*.
set(P:=fun x:state 64 F=>(YRY s x ev rec/\Yd9 s x ev rec) /\Yu8 x ev rec).
assert(Data:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye17 s x y ev rec Eq Live)|]|exact(Ydev x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(YeqP ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg1n s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg1o x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YE in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yj z rec i=Yj s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Y8;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yj z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yj z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q8S.
Module QCO.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE5 QQ QT.
Open Scope N_scope.
Import QaG Qaj Q8S QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qas.
Definition Yg1q {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\Ysj s b.
Lemma Yg1r {F}(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j -> ~YbE s t j ->Y7 s ->Yg1q s ->YdL s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc&b&Pc&Fetch&child&Active&Short).
unfold YE in Active;rewrite(proj1(proj1 L))in Active;injection Active as<-.
destruct(YlL s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yg1p(Ybg(YaX s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(Ysc s u t ev rec(f_equal(@Yx _)End)Seen).
Qed.
Definition YrS {F}(s t:state 64 F)j:=YfTG s t j/\ (YbE s t j \/ ~Yg1q s).
End QCO.
Module QmI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q1p Qfx QZE QcK Qao QG QT QJ QZ Qab QFK Qxe Qaq QaI Qdj Qco.
Open Scope N_scope.
Definition Yg1s {F}(en:state 64 F)msg addr:=forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya0 en Ycy entry ->forall site s f args b ls rt,reached Ycy entry site s ->YN site f args ->YbpE f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
End QmI.
Module QbQD.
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
Import QN QT QZ Qao QQ QfS Qa6 QaG.
Open Scope N_scope.
Import Qgi QtQ Qbb Qa3.
Import asm.
Import extra.
Import Q8W Qarf QJ Qac.
Import QbDE QBu Qdu QbD ProtectedGlobal Qaq Qaj.
Import QFO Qfn QeC Qy6 Qa3 QbDB Qab QgM QaD Qaz Qcd.
Lemma Yg1t {F} root(start origin s t:state 64 F)ev rec key q rv:let node:=DecCall key quad(strlit "stack_pop")[]q in mapped start ->YH ev ->w2n rec+104<=w2n ev ->reached root start node s ->Yjw origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->exists x z,reached root start q x/\Yjw origin x ev rec/\spendable x ev=spendable s ev/\ evaluate(q,x)=(Some(panSem.Return rv),z) /\Yl t=Yl z.
Proof.
intros node M Fr Gap At Live E.
destruct(Yfc root start s t _ _ _ _ _ rv At E)as(vs&p&ls&rt&val&mid&last&A&Look&_&Run&Visit&Tail&End&_).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(Yao7 _ _ _ _ _ _ _ _ E)]]).
assert(Here:YN node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(YfLu root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YfJV root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_&Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YDC origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yg1u f:=Ydx(map strlit["stack_pop";"pc_add"])f.
Import QbDP.
Lemma Yg1v wide:Yjs(YfM6 wide)Yg1u(YfM9 wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QSY.
Lemma Yg1w {F} wide(origin s x t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YE s ev ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfLm wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached(YfM5 wide)s(YfM9 wide)x ->Yjw origin x ev rec ->evaluate((YfM9 wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>Yjw origin y ev rec/\spendable y ev=spendable x ev).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B&A);split;[exact(YDC origin u v ev rec D B)|].
unfold spendable,Qa3.Ybk,Yj;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yg1u f=true ->YN site f args ->YcQ(YfM5 wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B&Bal)Enter Run Good.
assert(S:YfLs f=true)by(apply YmZ in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:Yz7 f=true)by(apply YmZ in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(YfLu(YfM5 wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YfJV(YfM5 wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(YfM6 wide)q=true ->Yea(YfM5 wide)s P q).
{ intros q Mark u r v Hit(B&Bal)Step Good.
destruct(YfMD wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K&G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(YBq(YfM5 wide)s P T Yg1u Helpers M(YfM6 wide)W(YfM9 wide) (Yg1v wide)x _ t At(conj Live eq_refl)E I)).
Qed.
Import Qb1b.
Local Opaque evaluate Yi guestAst.
Lemma Yg1x {F}(s:state 64 F) (base:word 64)args p ls rt:mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(Yefz s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base[(strlit "start",quad);(strlit "size",quad)]One(Yh guestFn_charge_with_memory)One p ls rt(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.
Theorem Yg1y {F} wide(s t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjw s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfLm wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate((YfM5 wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite YfMC in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(Yg1t(YfM5 wide)s s s t ev rec(strlit "start")(YfMB wide)rv M Fr Gap ltac:(rewrite<-YfMC;apply reached_root)Live FirstRun)as(x&z&At1&L1&Bal1&End1&Z1).
destruct(Yg1t(YfM5 wide)s s x z ev rec(strlit "value")(YfMA wide)rv M Fr Gap At1 L1 End1)as(y&u&At2&L2&Bal2&End2&Z2).
unfold YfMA in End2,At2.
destruct(YaE(YfM8 wide) (YfM9 wide)y u rv eq_refl End2)as(after&Charge&End).
assert(Visit:reached(YfM5 wide)s(YfM9 wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfM8 in Charge.
destruct(YbM _ _ _ _ _ Charge I)as(vs&pc&ls&rt&val&mid&A&Look&Exec&_& ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in*end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply Yeqq;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(YfLr s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(Yg1w wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit(YDC s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YfKj y argv pc ls rt My Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply Yg1x;[exact My|exact Enter]).
rewrite Three in Base;injection Base as<-.
destruct L2 as(B&Buf&Arena).
pose proof(proj1(YfKe(set_locals ls(dec_clock y))mid val ev rec(n2w 3)a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QbQD.
Module QbQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbU Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QRx Qfr Qt8 QfS Qwc QbQD QFO QGg QSY.
Theorem Yg1z {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y7W wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjw s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfLm wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YsQ s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=YaY(Ybg(YaX s)pc)(w2w b))in Body.
assert(Route:exists cost,Yf6(w2w b:word 64)dispatcher=Some(cost,Some(Yki(YfMF wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YfMG. }
destruct Route as(cost&R);destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfMH wide)as Fn.
destruct(YaT6 _ _ en z rv(proj1 M) (Yxk _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Yg1y wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qa3.Ybk,Yj;rewrite Mem;exact Debit.
Qed.
Theorem Yg20 {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y7W wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjw s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YsQ s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yg1z wide s t b price ev rec cur gas);eauto;now left. Qed.
End QbQE.
Module QbQF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbL QaA Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbK Qcn QbU Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qcj Qbr QG Qaw QaR Qah Qa5.
Import SourceSemantics.
Import Qj5 Qa5 Qkx Qcj Qer QAi Qg3 QVO Qh7 Qb6 QcH QbEF QyI Q4Q Qk8 QbK QuZ Q2d QbI QE5 QkT QbQE QGg Qet.
Theorem Yg21 wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YNY start ->Yg3 start ->reached QG.entry_call start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YsQ(dec_clock s)t e ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->YfT9 wide(dec_clock s) ->YAa d s=Some n ->exists depth,YcBu depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(YfDj _ _(YfSP input ctxt s0 k D Banks Sites s At On Tick))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(Ygb start M0(Yab _ _ _ D)(Ygc _(proj1 M0)Sites))as(U&P).
pose proof(Yma start s Yb7 0 M0(Yab _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YfTC wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YC6(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr&Pc0&B0).
set(byte:=(n2w(Y7W wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(Y7W wide))by(destruct wide;reflexivity).
rewrite<-ByteCast in B0.
assert(Em:empty_word s)by exact(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y3h(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YCe(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(YgI(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=Y7W wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0&Al&Checked).
destruct(YfTB wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur&gas&Len&Gas&Cap&Align&Roof).
pose proof(Yg1z wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold Y3h;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfSR(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfSU(Ybg(YaX(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(YgI(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+unfold Y3h;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfT0(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfSy(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem Yg22 wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YNY start ->Yg3 start ->reached QG.entry_call start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YsQ(dec_clock s)t e ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->YfT8 wide(dec_clock s) ->YAa d s=Some n ->exists depth,YcBu depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yg21 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC(YfTA wide(dec_clock s)Mem)).
Qed.
Theorem Yg23 wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YNY start ->Yg3 start ->reached QG.entry_call start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->YsQ(dec_clock s)t e ->source_work YF YR(dec_clock s)=Some j -> ~YbE(dec_clock s)t j ->YfT7 wide(dec_clock s) -> (forall ev,YE s ev ->Yad s ev/\YdH s ev) ->YAa d s=Some n ->n<=200000001 ->exists depth,YcBu depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(Yg22 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(Ye24 s ev d n Active Align Input Limit)).
Qed.
End QbQF.
Module QbQG.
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
Import QyQ.
Open Scope N_scope.
Import QT Qab Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QIr QJ QQ Qh7 QRz Qa61 QFX Qyb QVO QDH QbR.
Definition Yg24 {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayU s) /\ (forall s t b,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->Yaxh b=true ->YayI(dec_clock s)t b ->YayV(Yl s)) /\ (forall s t e n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t e ->YayQ e ->YeY s n ->n<=credit ->exists m,YeY t m/\m<n).
Lemma Yg25 {F} root(start:state 64 F)credit:Yg24 root start credit ->Ye26 root start credit.
Proof.
intros(Basic&Rejected&Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(QaA.YaD YF YR(dec_clock s))as(j&W).
destruct(YC6(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(YayJ(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b&k&Returned)|(b&k&h&Failed&Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|Rest].
+exact(YayG s t b k n(proj1 M)Known(YayX s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(Yaxj(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(Yaxh b)eqn:B.
+apply(YayP(dec_clock s)t b n(proj1 M) (YayY(Yl s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
*exact(YKV s(dec_clock s)n eq_refl eq_refl Pot).
*exact B.
*exact Path.
+exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QbQG.
Module Qtx.
Import Base.
Import QeI.
Open Scope N_scope.
Import Qb4.
Definition Yg26:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.
Theorem Yg27:YdfG YWd=Some Yg26.
Proof. vm_compute;reflexivity. Qed.
End Qtx.
Module Q3M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaA Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import Qj5 Qa5 QbR Qer Qh7 QbI QE5 Qet Qmo.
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
Import QyQ.
Open Scope N_scope.
Import QN QT Qab Qbd Qap.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QIr QJ QQ Qh7 Qa61 Qyb QbR.
Definition Yg28 {F}(s t:state 64 F):=exists wide j,source_work YF YR(dec_clock s)=Some j/\~YbE(dec_clock s)t j/\ YfT7 wide(dec_clock s) /\forall ev,YE s ev ->Yad s ev/\YdH s ev.
Definition Yg29 {F} root(start:state 64 F) (credit:N):= (forall s t b k,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayU s) /\ (forall s t b,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->Yaxh b=true ->YayI(dec_clock s)t b ->YayV(Yl s)) /\ (forall s t e n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t e ->YayQ e ->YeY s n ->n<=credit ->~Yg28 s t ->exists m,YeY t m/\m<n).
End Q3M.
Module QbQH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe3 QN QT Qqu Qrf FrameIterationWork Qer QGg Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG Qbv Qa3.
Definition Yg2A {F} (s:state 64 F)(b:word 8):=exists ev wide a c d h,YE s ev/\w2n b=Y7W wide/\ fst(evaluate(Yh guestFn_stack_pop,Yl s))=Some(panSem.Return(Yjp a c d h)) /\ w2n(Y8(memory s)ev 32)<w2n(Yhv a c d h)+(if wide then 32 else 1) /\ wide=true/\ dimword 64+w2n(Y8(memory s)ev 40)<w2n(Yhv a c d h)+32.
Import QJ Qer QaI Qa5 FrameIterationWork.
End QbQH.
Module QbQI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qa5.
Import SourceSemantics.
Import Qj5 Qa5 Qkx Qer QAi Qg3 Qh7 Qb6 QE5 QkT Qet QbQF QbQG Qmo.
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
Import QyQ.
Open Scope N_scope.
Import QN QT Qab Qbd.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ QQ Qh7 Qyb Qbv Q3M QkT QE5 QZ.
Definition Yg2B {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t e ->YayQ e ->YeY s n ->200000001<n<=credit ->Yg28 s t -> (exists ev,YE s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615) ->exists m,YeY t m/\m<n.
Theorem Yg2C input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YNY start ->Yg3 start ->Yg29 QG.entry_call start credit ->Yg2B QG.entry_call start credit ->Yg24 QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic&Rejected&Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Yg28 s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(YZ9 s n)Pot)as(d&Read).
pose proof Aligned as(wide&j&Work&NC&Fetch&Placed).
destruct(classic(exists ev,YE s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+destruct(Yg23 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth&Check).
unfold YcBu in Check;destruct(YAa depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply YZ9;exists depth;exact Next|now apply N.ltb_lt].
+exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:YfT8 wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf&len&Len&Align);split;[exact Buf|].
unfold YL5;apply andb_true_iff;split.
- apply N.eqb_eq;unfold Y8,Yj in*;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(Y8(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(Y8(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(Y8(memory s)ev 64));change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yg22 wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth&Check).
unfold YcBu in Check;destruct(YAa depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply YZ9;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End QbQI.
Module QbQJ.
Import QxS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qcj QAi Q9a Qer QxG Qa3 Qh7 Qa5 FrameIterationWork Qbn Qas Qar3 QbK QxY QQ Qah Qaw QJ QN QT Qab Qbr QaR QbL QaI QaJw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb6 QcH QbF Qw5 QbEF Qkx QPa Q3M.
Definition Yg2D {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t e ->YQt e ->YQH e=false ->YQl e=false ->YeY s n ->n<=credit ->~Yg28 s t ->exists m,YeY t m/\m<n.
Theorem Yg2E input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YNY start ->Yg3 start ->Yg2D QG.entry_call start credit ->Yg29 QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygb start M0(Yab _ _ _ D)(Ygc _(proj1 M0)Sites))as(U&P).
assert(Fields:forall s,reached QG.entry_call start Yb7 s ->Ymw s ->clock s<>0 ->YayZ s/\Ybt9 s/\Y7 s/\empty_word s).
{ intros s Hit On Tick.
destruct(YfSP input ctxt s0 k D Banks Sites s Hit On Tick)as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
assert(Head:Ydyn s)by(exists ev,rec,tail,root,stack;auto).
pose proof(Yma start s Yb7 0 M0(Yab _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(YeQ input ctxt s0 k QG.entry_call Yb7 s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(YcBt s child r older Ch)as(d&I);apply YcBk.
exact(proj1(Ydyo s d child r older Head I)).
- intros child r older Ch;destruct(YcBt s child r older Ch)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Ord);apply(YcBo s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(Ydyo s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yayb ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo&_&_&Empty).
apply(Yayc(Yl s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Ys5(Yl s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo&Ops&Arena&Empty).
refine(Ydym s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qak Qco Qaq QhK Qdu Qao.
Import asm.
Import panLang.
Import Q6Y.
Import Parameters.
Import Qrd Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QB9 QaMq Qyp QaMp QaMw QaMn.
Local Opaque guestAst Yi evaluate.
Definition Yg2F(p:prog 64)f:=YcOO f||bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcO3).
Example decoder_writer_sites:site_writer_check YcOM(fun _ _=>false)Yg2F decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yg2G input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr -> (forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YN q g xs ->List.In g YcOD ->QJ.entry_call u g xs body loc sh ->Yfs body(set_locals loc(dec_clock u))addr) ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YbRF YcOM(fun _ _=>false)Yg2F decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yg2F in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+unfold YcOO in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yi(strlit "mpt_fail")=Some([(strlit "code",One)],(Yh guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs&_&Lu&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ en C _ _ Visit)Fn Lu)as ->.
apply(YbRF(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yh guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YcOJ start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YcOM in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+apply existsb_exists in Fixed as(i&Inside&Eq);apply bool_decide_spec in Eq;subst a.
destruct(YcOa start s u site args _ ls rt i e v(proj1 M) (YZA input ctxt s0 k D)At Here Enter Visit Val)as(w& ->).
exact(YcOK _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(YaeD e u v Scalar Val)as(w& ->);split;[|exact Logic.I].
pose proof(YcP3 start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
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
Import Qcd QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qak Qco Qaq QhK Qdu Qao Qk5 Qav.
Import asm.
Import panLang.
Import Parameters.
Import QEj QY.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QB9 QaMp QaMn QcK QbQK Qch Qk5 Qcd.
Local Opaque guestAst Yi evaluate.
Definition Yg2H:=Eval vm_compute in List.filter Y2O(subs(Yh guestFn__rlp_validate_items_body)++subs(Yh guestFn_rlp_list_to_slices)).
Definition Yg2I(q:prog 64):=match q with|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Yg2H) |StoreByte _ _=>true|_=>false end.
Definition Yg2J:=Eval vm_compute in grow_preparation 12 YcOD.
Definition Yg2K:=Ydx Yg2J.
Example rlp_writers_closed:forallb(YaG Yg2I Yg2K)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma Yg2L g:List.In g YcOD ->Yg2K g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Yg2M {F}(en:state 64 F)addr:=forall a e u dst v,List.In(Store a e)Yg2H ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yg2N input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yg2M(set_locals ls(dec_clock s))addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yg2G input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ start Cs _ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in*;pose proof(YJ _ en C _ _ Visit)as Cu.
pose proof(YeL _ _ rlp_writers_closed u g xs body loc sh Cu Entry(Yg2L g In))as Checked.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaS _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[Yg2I]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p&Ip&Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(reached_trans _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaS _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QbQL.
Module QbQM.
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
Import Qcd QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import Qco QhK Qdu Qao QaM Qk5.
Import asm.
Import panLang.
Import Parameters.
Import Qrd QEj.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QB9 QaMp QcK QbQK Qch Qk5 Qcd.
Local Opaque guestAst Yi evaluate.
Import QbQL Qbg QbEe QMk QLM Qa0O QaM.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yg2O {F}(en:state 64 F)addr:code en=Yi ->YdKM push_locals en ->YdKF en addr ->Yfs Y6R en addr.
Proof.
intros C Loc Room;unfold Y6R.
apply(YfUI en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition Yg2P:=Eval vm_compute in List.filter Y2O(subs Ya8W).
Definition Yg2Q(q:prog 64):=match q with Store a(Var Local k)=>match Yzh(strlit "rec")a with Some _=>Ydx(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Yg2R(q:prog 64):=match q with DecCall k One f[Const n]_=>bool_decide(k=strlit "rec") &&bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition Yg2S:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition Yg2T:=Ydx Yg2S.
Example parser_push_cut:forallb(cut_entry Yg2R Yg2Q Yg2T)(functions guestAst)=true/\ Yft Yg2R Yg2Q Yg2T decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaV.
Example push_bindings:YeI Yg2R decoder_body=[Y6R].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yg2Q Yg2P=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yg2U:=Eval vm_compute in List.filter Y2O(subs(Yh guestFn_rlp_list_to_slices)).
Example parser_store_partition:Yg2H=Yg2P++Yg2U.
Proof. reflexivity. Qed.
Theorem Yg2V {F}(en:state 64 F)addr:code en=Yi -> (forall x,reached decoder_body en Y6R x ->YdKM push_locals x/\YdKF x addr) -> (forall a e u dst v,List.In(Store a e)Yg2U ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->Yg2M en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:Yft Yg2R Yg2Q Yg2T(Store a e)=false).
{ cbn[Yft Yg2R];assert(W:Yg2Q(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yfz _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q&x&K&At&R).
pose proof(Yc3 Yg2R _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh&Room).
exact(proj1(Yg2O x addr(YJ _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QbQM.
Module QbQN.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import Qco QhK Qdu Qao QaO.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QB9 QaMp QcK QbQK.
Local Opaque guestAst Yi evaluate.
Import QbQL QbEe QMk QLM Qa0O.
Import alist.
Import QbQM Qro Qsh QaO SiteTracker QI1 QaV.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma Yg2W {F}(s:state 64 F)x sh v:YdKM push_locals s ->push_shape x sh=true ->shape_of v=sh ->YdKM push_locals(set_var x v s).
Proof.
intros P Ty<- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as<-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma Yg2X {F} p(s t:state 64 F)r:shape_checked p=true ->YdKM push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YdKM push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YbFQ x p Check s t r Run Ok)as Same;unfold YKa in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yg2Y {F} p(s u:state 64 F)q:shape_checked p=true ->decls_good push_shape p=true ->YdKM push_locals s ->lreach p s q u ->YdKM push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true/\decls_good push_shape q=true/\YdKM push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C&G&Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply Yg2W;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(Yg2X _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(Yg2X _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(Yg2W(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition Yg2Z(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg2R(fst(snd(snd d)))with[]=>true|_=>YcLz push_shape d&&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb Yg2Z(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem Yg2a {F}(en x:state 64 F):code en=Yi ->reached decoder_body en Y6R x ->YdKM push_locals x.
Proof.
intros C Hit;destruct(YOX _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ Yg2R Inside eq_refl)as Bad;change(List.In Y6R[])in Bad;contradiction.
- pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ Yg2R Inside eq_refl)as Mark.
pose proof(YJ _ _ C _ _ At)as Cs.
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool eqn:OK in Look;[injection Look as<- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg2Z in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg2R body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yg2Y body _ x Y6R Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.
Definition Yg2b {F}(en:state 64 F)addr:= (forall x,reached decoder_body en Y6R x ->YdKF x addr) /\ (forall a e u dst v,List.In(Store a e)Yg2U ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yg2c {F}(en:state 64 F)addr:code en=Yi ->Yg2b en addr ->Yg2M en addr.
Proof.
intros C[Room Slices];apply(Yg2V en addr C);[|exact Slices].
intros x At;split;[exact(Yg2a en x C At)|exact(Room x At)].
Qed.
End QbQN.
Module QbQO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qad QOU SiteTracker QI1 QaV QQ QN QJ Qaf QY Qco Qac Qro QJf Qw8 QRk QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition Yg2d(q:prog 64):=match q with|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&match e with|Var Local t=>bool_decide(t=strlit "total") |Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off") |_=>false end|_=>false end.
Definition Yg2e(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg2d(fst(snd(snd d)))with|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb Yg2e(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg2f input ctxt initial k root en u de dv dst v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)root en ->mapped en ->collect_sites Yg2d root=[] ->Yg2d(Store de dv)=true ->reached root en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YOX _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YJ _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs&_&Look&_).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg2e in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg2d body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct YeTF as(rf&Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> &P&Len& ->).
pose proof(reached_child _ _ _ _ _ _ At(YePk _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YeTH _ u 0 P Len de dv dst v Me ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(intros y shape0 argv tl st Within;destruct(Ydae input ctxt initial k y shape0 argv tl st Decls(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ Re(Yaa _ _ _ _ Within))))as(hp&Ptr&_&Hi&_);exists hp;split;[exact Ptr|split;[lia|exact Hi]])Inside D V)as(_&Below&Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yy)with scratchStart in Below;lia].
Qed.
End QbQO.
Module QbQP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QlT QYq QcP Qdj Qav Qke QiY.
Open Scope N_scope.
Import QYK Qa0O.
Definition Yg2g(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:forallb(YaG Yg2g YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg2h {F}(en st:state 64 F)cap:code en=Yi ->Yek cap(globals en) ->reached Ya0 en Y6R st ->Yek cap(globals st).
Proof.
intros Code Init To.
assert(Prior:YbqB en cap 0).
{ intros u sh tail At _;exact(YbqI en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya0 en p s -> (Yq2 p/\Yek cap(globals s)) \/excludes_site Yg2g YmP p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqG en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeL Yg2g YmP parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YBS Yg2g YmP parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaS _ _ parser_outside_arena_writers _ st _ st(YJ _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QbQP.
Module QbQQ.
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
Import QRk QU QT QN QJ Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEe Qaa Qco QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QajD QbEq SiteTracker Qkz QjZ Qw8 QCz.
Import QbEr Q1p Qxe.
Import QbEs.
Import QbEw Qex QEg.
Definition Yg2i:=match YfVS with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition Yg2j:=match Yg2i with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg2k:=match Yg2j with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition Yg2l:=match Yg2j with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg2m(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma Yg2n {F}(s:state 64 F)k i hp dst:Ya s k hp ->eval s(Yg2m k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[Yg2m eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.
Theorem Yg2o input ctxt s0 k en u de dv dst v addr src n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfVS en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->scratchStart<=w2n addr ->lreach YfVS en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(Yjk(strlit "code")YfVS en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(Yjk(strlit "code_len")YfVS en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yg2i)en(Store de dv)u)in L.
apply Yf9 in L;destruct L as[[Eq _]|(b&ls&rt&h&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
destruct(YePz h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in*.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(Yjk(strlit "h")Yg2i x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start Yg2i x)by exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[Yg2i YfVS Yh guestFn_set_code]in L;fold Yg2j in L.
apply Yew in L;destruct L as[[Eq _]|[L|(y&Hash&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply Yf9 in L;destruct L as[[Eq _]|(b1&ls1&rt1&eq&z1&E1&R1&Sh1&Got1&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in*.
cbn[Yg2j Yg2i YfVS Yh guestFn_set_code]in L;fold Yg2k Yg2l in L.
apply Yew in L;destruct L as[[Eq _]|[L|(y2&Cond&L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YFn in L;destruct L as[[Eq _]|(w&Guard&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply Yf9 in L;destruct L as[[Eq _]|(bs&lsl&rts&sl&zs&Es&Rs&_&_&L)];[discriminate Eq|].
destruct(YfV4 x1(n2w 16)addr(YJ _ _ C0 _ _ Alloc) (Ydae input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)as(base& -> &Bound&Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(Yjk(strlit "sl")Yg2k _ _ u eq_refl L);cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold Yg2k in L;apply Yew in L;destruct L as[[Eq _]|[L|(y3&_&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as<-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+apply Yew in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
pose proof(Yg2n u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;rewrite Yo in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply Yf9 in L;destruct L as[[Eq _]|(ba&la&ra&va&za&Ea&Ra&Sha&Gota&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold Yg2l in L;apply Yew in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(Ydam input ctxt s0 k(strlit "a")_ after addr D Cp(YJ _ _ C0 _ _ Cp)High Copy)as(base&A&Bound&_).
apply Yew in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(Yg2n _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yo in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbQQ.
Module QbQR.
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
Import Q1p Qkh Qg1 QG Qmo Qah QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YXy.
Import Qaq Qdj Qjd Qjt Qxe QG QbQL Q1p QFK QZE Qao Qa6 QaP Qco QY Qaf QJ.
Import finite_map.
Import QbQN QbQM QbQO QB9 Qac QbQP QaEu QcP QaMp Qak QcK.
Example slice_descriptor_marks:forallb Yg2d Yg2U=true.
Proof. reflexivity. Qed.
Import QbEs QbEr QbEw QbEo QbQQ QbIj QbIl QbJ2 QbJ1 Qnr QbK8 QE7.
Definition Yg2p {F} site f b(en:state 64 F)addr:=f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then YfiA(Yh guestFn_increment_nonce)en else if bool_decide(f=strlit "set_code")then YfiA YfVS en else if bool_decide(f=strlit "htab_set")then Yfh9 site=false ->YfhJ site=false ->exists hp r,YIb en hp r else if bool_decide(f=strlit "recover_authority")then True else Yfs b en addr.
Lemma Yg2q {F}(start en:state 64 F)rec cap:panSem.code start=Yi ->reached QG.entry_call start Ya0 en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->Yek cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YF6 _ _ C Depth)as(_&actual&Name&fp&sp&Fp&Sp&Range).
rewrite Cur in Name;injection Name as<-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
Theorem Yg2r input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 en ->reached Ya0 en site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yek(w2n addr)(globals en) ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(reached_trans _ _ _ _ _ _ Depth Within)as At.
apply(Yg2N input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yg2c(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(YbI _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yg2h en x(w2n addr)(Qaf.YJ _ _(proj1 M)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Inside Push))as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yg2f input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D(YbI _ _ _ _ _ _ _ _ _ At Here Enter)Ms eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yg2s input ctxt s0 k en entry site s f args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya0 en ->reached Ya0 en Ycy entry ->reached Ycy entry site s ->YN site f args ->QJ.entry_call s f args b ls rt ->scratchStart<=w2n addr ->Yek(w2n addr)(globals en) ->Yg2p site f b(set_locals ls(dec_clock s))addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(reached_trans _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(Yg2r input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(reached_trans _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(YLP,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(Qaf.YJ _ _ C _ _ At)Fn Look)as ->.
exact(Yflt input ctxt s0 k _ addr D(YbI _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(Yfi4 input ctxt s0 k s args b ls rt addr D Enter(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(Yfh9 site)eqn:Mark;[exact(YfhD input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(YfhJ site)eqn:Rec;[exact(YfhK input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YfUr entry s site args b ls rt(Qaf.YJ _ _ C _ _ Root)Local Here Enter)as(-> &src&n&Src&Len&Small).
pose proof(YbI _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfVU input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(YfiC input ctxt s0 k YfVS _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yg2o input ctxt s0 k _ u de dv dst v addr src n D(reached_trans _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(Yg2r input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(Qaf.YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(YbI _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfV8 input ctxt s0 k _ addr D(reached_trans _ _ _ _ _ _ Root Inside)High).
apply(YfVG input ctxt s0 k entry _ addr D Root Inside High(YfiC input ctxt s0 k(Yh guestFn_increment_nonce)_ addr D(reached_trans _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(Yg2r input ctxt s0 k en q u xs body loc sh addr D Depth(reached_trans _ _ _ _ _ _ Deleg(reached_trans _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QbQR.
Module Q5S.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qao QbJ2 QbQR Qxe QY QJ Qaq Qaf QG QZE QcK QbEo QbEr QN QT QbEs Qak QE7.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yg2t {F}(en:state 64 F):code en=Yi ->YfiA Ycy en ->forall site s f args b ls rt,reached Ycy en site s ->YN site f args ->YbpE f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->forall addr,Yg2p site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:YfiA b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside L)H K E). }
unfold YbpE in Class;apply existsb_exists in Class as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YfUr _ _ _ _ _ _ _ C Visit Here Enter)as(-> &_);exact Child.
- intros _;pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.
End Q5S.
Module QbQS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj QbN QcB QaEq Qaf Qaq QaV QaI Qak QaEu Qaj Qab.
Local Opaque evaluate Yi guestAst.
Lemma Yg2u {F}(s t:state 64 F)v:evaluate(Yb9v,s)=(Some(panSem.Return v),t) ->Yx t=Yx s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yg2v {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya0 en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep Ya0 en/\ Yx en=Yx prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygd _ _ _ D P QG.entry_call start en Ya0 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybq4 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkQ _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkQ _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkQ _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkQ _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbA0 in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbA1 in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YJ _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9v,One)))by(vm_compute;reflexivity).
unfold Y8H in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg2u _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
End QbQS.
Module QbQT.
Import QaI.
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
Import QG QbN Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qfx.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QfQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaI QJ Qfp QbJ.
Import alist.
Import Qaf QG QfQ QbN.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCX Qfx QfQ.
Import Qdj QbQS Q8X QaEq QbN QjA Qaf.
Theorem Yg2w {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya0 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya0 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C At;destruct(Yg2v start depth C At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkQ _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbN.after_open_site in Ev;inversion Ev;subst.
destruct(YkQ _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YPI in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkQ _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YecJ o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YPI=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfC v Sh)as(child& ->)end.
match goal with E:evaluate(YfJ,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
End QbQT.
Module QbQU.
Import QaI.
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
Import QbJ QdR Qfp Qfx.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QfQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU Qaj QaI QJ Qfp QbJ.
Import alist.
Import QG QfQ.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCX QdR Qfx QfQ.
Import Qdj Q9W QjA QbQT Q9n Qgm QaX Qa4.
Definition Yg2x {F}(start o:state 64 F)msg:=exists en site w,reached QG.entry_call start Ycl en/\Ya en(strlit "msg")msg/\ Yx o=Yx en/\reached Ycl en root_open o/\ reached QG.entry_call start site w/\Ya w(strlit "msg")msg/\Yx en=Yx w/\ (site=Yfn \/(site=YrI(strlit "process_message") /\exists wrapper c sc m,reached QG.entry_call start YhF wrapper/\follows_route Y0y YhF wrapper site w/\ In c[YhN;YcO] /\reached QG.entry_call start c sc/\Ya sc(strlit "m")m/\ Ya wrapper(strlit "msg")m/\Yx wrapper=Yx sc)).
Theorem Yg2y {F}(start o:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->Yg2x start o msg.
Proof.
intros C Ro Msg;destruct(Yecm start o msg C Ro Msg)as(en&Ren&Men&Gen&Path).
destruct(YbRs _ _ _ _ _ start en msg process_callers C Ren Men)as(site&w&In&Rw&Mw&Gw).
exists en,site,w;do 7(split;[assumption|]).
destruct In as[<-|[<-|[]]];[left;reflexivity|right;split;[reflexivity|]].
destruct(YeO _ _ _ _ start w ordinary_route_checked C Rw)as(wrapper&R&Route).
destruct(YecK _ _ _ _ _ start wrapper route_callers C R)as(c&sc&m&I&Rc&Mc&Mw' &G).
exists wrapper,c,sc,m;auto 9.
Qed.
Theorem Yg2z {F}(start depth:state 64 F):code start=Yi ->reached QG.entry_call start Ya0 depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\ reached preparation prep Ya0 depth/\Yx depth=Yx prep/\ reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Yg2x start o msg.
Proof.
intros C At;destruct(Yg2w start depth C At)as(prep&o&ls&rt&child&t&msg&P&Path&Same&Ro&E&Run&Bound&Arg).
exists prep,o,ls,rt,child,t,msg;do 8(split;[assumption|]);exact(Yg2y start o msg C Ro Arg).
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
Import Qaa QCX QbOe QaI Qag Qjq Qai QmW QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qah QU Qaw QBb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg30 input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yx depth=Yx t ->Ya o(strlit "msg")msg ->Yfz9 o msg ->Yj depth child 112=Word msg/\Yfz9 depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key&hp&H&Sized&Base&End&Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start YfJ en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YWU en t _ Run)as Step.
destruct(Y5L start en(lower+1)Map(Yab _ _ _ D)U P V ltac:(lia))as(h&fp&sp& (Ptr&_) &_&Cap&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field&Keep).
assert(C:code o=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yap _ _ opening_heap_table(YfJ,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
exists key,hp;split;[unfold Yn;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yj;rewrite M,Keep;[exact Slot|].
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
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
Import QaI Qai QmW QZ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qah QU Q9X Qbt Qaw QoN Qaa QaX Qqk QKi QjL Qxh Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg31 input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YhN sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->reached QG.entry_call start YhF e ->Ya e(strlit "msg")msg ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->memory o=memory w ->exists te,Yht o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YJs start sc msg lower M(Yab _ _ _ D)Rc U P Time Mc)as(ptr&_&Region&Field).
destruct(Yd1g input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te&_&TEnd&MEnd&E&Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(Y15 sc e msg Gl Region)as Reg.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _ Re).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
assert(Cell:Yj e msg 24=Word ptr)by(unfold Yj;rewrite Mem;exact Field).
destruct(YRG e mid r msg ptr C Me Reg Cell Pre)as(-> &_).
pose proof(YecW _ _ _ Tail)as ->.
destruct Reg as(hp&fp&sp&Ptr&Ord&Ext).
destruct(YMB e mid YdO hp fp sp C Ptr Ord Pre)as(_&_&_&Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yj;rewrite MemO,Keep,Mem;[exact E|rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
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
Import QaI Qai QmW QfQ QJ Qaf QG Qaj QN QT Qfp QbJ QU QaX Qa4 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQW Q9n QaNe QaKm QaJ.
Definition Yg32 {F}(start o:state 64 F)msg:=exists en w,reached Ycl en root_open o/\Yx o=Yx w/\ ((reached QG.entry_call start Yfn w/\Ya w(strlit "msg")msg/\reached Yfn w Ycl en) \/ (exists sc e,reached QG.entry_call start YcO sc/\Ya sc(strlit "m")msg/\ reached YcO sc YhF e/\Ya e(strlit "msg")msg/\Yx e=Yx sc/\ follows_route Y0y YhF e(YrI(strlit "process_message"))w/\ reached(YrI(strlit "process_message"))w Ycl en)).
Theorem Yg33 input ctxt s0 k o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg -> (exists te,Yht o msg te) \/Yg32 start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yecm start o msg C Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(Yecn _ _ _ _ _ start en process_callers C Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(YeO _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(Yecn _ _ _ _ _ start e route_callers C Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(YcSQ _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YJ _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yg31 input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHN _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yay _ _ _ _ Pc);pose proof(Yay _ _ _ _ Steps);pose proof(Yay _ _ _ _ Pw);pose proof(Yay _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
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
Import QbOe QaI QmW QfQ QJ QG QN QT Qfp QbJ QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfx QbQX QBb.
Definition Yg34 {F}(start:state 64 F)lower:=forall o msg,reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->Yg32 start o msg ->(exists te,Yht o msg te) \/Yfz9 o msg.
End QbQY.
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
Import QCX QbN QaI QfQ QJ Qaf QG QN QT Qfp QbJ QU QBb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaEq Q8X QjA.
Theorem Yg35 {F}(start prep:state 64 F):code start=Yi ->reached QG.entry_call start preparation prep ->exists o ls rt child t msg,reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt/\ evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(YkQ _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbN.after_open_site in Ev;inversion Ev;subst.
destruct(YkQ _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YPI in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(YkQ _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YJ _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YecJ o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YPI=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfC v Sh)as(child& ->)end.
match goal with E:evaluate(YfJ,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
Qed.
End QbQZ.
Module QbQa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOe QaI Qai QmW QZ QJ QG Qaj QN QT Qfp QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbQV Qfx QaG QbQX QBb QbQY QbQZ.
Theorem Yg36 input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg34 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx depth=Yx prep ->YE depth ev ->Yj depth ev 112=Word msg ->Yj depth msg 8=Word te ->Yj depth te 152=Word count ->count<>n2w 0 ->Yfz9 depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg35 start prep C At)as(o&ls&rt&child&t&m&Ro&Enter&Run& -> &Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yx depth=Yx t)in Same.
destruct(Y1K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YE in Active;rewrite G,Ev in Active;injection Active as<-.
pose proof(YWU _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,Yht o m env) \/Yfz9 o m).
{ destruct(Yg33 input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env&Empty)|Recipient].
- destruct(Yd1e input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)as(Link&_&_&E&Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yj in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yj in Link,E,Z;rewrite Link in Message;injection Message as<-.
rewrite E in Env;injection Env as<-;rewrite Z in Count;injection Count as<-;contradiction.
- destruct(Yg30 input ctxt s0 k o ls rt t child depth lower m D U P Ro Enter Run T Same Named Recipient)as(Link&Words).
rewrite Link in Message;injection Message as<-;exact Words.
Qed.
End QbQa.
Module QOj.
Import Base.
Import words.
Import panSem.
Import QZ QdZ QaQ.
Definition YNx {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=exists from(regions:word 64->N->Prop),Yj s msg 16=Word from/\Yca 20 regions from/\ YZ s bs tx msg fence first regions.
Import Qbs Qxw Qaa.
Open Scope N_scope.
Lemma Yg37 {F}(s t:state 64 F)bs tx msg fence first h top:YNx s bs tx msg fence first ->table_heap_frame s t h top ->w2n msg+176<=w2n h ->YNx t bs tx msg fence first.
Proof.
intros(sender&regions&Cell&Query&Group)Frame Limit.
pose proof Group as(h0&os&fs&ws&H0&A&_).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
exists sender,regions;split.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yo by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YF7 s t bs tx msg fence first h0 top regions Group H0(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame) (table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QOj.
Module QHf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qvc Qck Qat Qan Qae QG QJ Qa4 QU QT.
Open Scope N_scope.
Import Qew QRP QIY QGU Qlf Qb3K QZ.
Definition Yg38 {F}(e:state 64 F)(bs:word 64):=exists tx key,Ya e(strlit "tx")tx/\Yj e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg39 {F}(e site:state 64 F)msg bs:Yej3 site msg(Yels e) ->Yg38 e bs ->Yej3 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros(key&Target&Dest&Safe&FromTx)(tx&actual&Named&Cell&Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as<-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.
Import Qv4 Qg2 Qdi QaC QmW QZ QOj.
Definition YOR {F}(start site:state 64 F)bo arr pl rows n bs c protected:=exists tx log buf directory floor fence e,reached QG.entry_call start Yee e/\reached Yee e YcO site/\Yn e fence/\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)Ybt=Some(ValWord buf) /\ w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ Ya2 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ygy site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\ Yfn7 site bs pl rows n bo arr tx log buf c directory floor fence/\ (forall msg first,YNR site msg fence first ->YaV site bs tx msg fence first(YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\YeiA site bs tx fence/\storage_before site tx fence) /\ exists msg first,Ya site(strlit "m")msg/\YNR site msg fence first/\(exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216) /\YNx site bs tx msg fence first/\(Yj site msg 24=Word(n2w 0) ->Yht site msg fence) /\Yej3 site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg3A {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:YOR start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216.
Proof.
intros(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&_&m&first&Named&_&Cap&_)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as<-;exact Cap.
Qed.
End QHf.
Module QbQb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOe QaI Qai QmW QZ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad QU Q9X Qbt QoN Qaa QaX Qa4 QjL Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbt Qx5 Qwo QHf Qlf.
Local Lemma Yg3B(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.
Theorem Yg3C {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YOR start sc bo arr pl rows n bs c protected ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w -> (exists te,Yht o msg te) \/Yfz9 o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&_&_&Install&mv&first&Named&Warm&_&_&Empty&key&Target& (Dest&_) &Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as((top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_) &_).
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low&High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized&Gap&Link&Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yj;rewrite Mo,Keep,Me; [exact Link|rewrite Yo by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yo by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Yg3B key Low).
right;exists key,(Yac top(n2w 96));split;[unfold Yn;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yj;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yo by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbQb.
Module Qrt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbOe QaI Qai QmW QZ QJ QG Qaj QQ QN QT Qfp QbJ Qae QU QaX Qa4 QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaJ Qwo QHf Qlf.
Import QbQb QbQY.
Definition Yg3D {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YOR start sc bo arr pl rows n bs c protected.
Definition Yg3E {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start Yfn w ->lower<=clock w ->Ya w(strlit "msg")msg -> (exists te,Yht w msg te) \/Yfz9 w msg.
Lemma Yg3F {F}(s t:state 64 F)msg:Yx t=Yx s ->Yfz9 s msg ->Yfz9 t msg.
Proof.
intros D(key&hp&H&Msg&Low&High&Slot).
exists key,hp;split;[unfold Yn;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yj;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Yg3G {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg3D start lower ->Yg3E start lower ->Yg34 start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en&w&Path&Same& [Creation|Call]).
pose proof(Yay _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(Yay _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te&Empty)|Words].
+left;exists te;unfold Yht,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+right;exact(Yg3F w o msg Same Words).
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(Yay _ _ _ _ Path);pose proof(Yay _ _ _ _ Pw);pose proof(YOg _ _ _ _ _ Route);pose proof(Yay _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo&arr&pl&rows&n&bs&c&prot&Cat).
exact(Yg3C start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qrt.
Module Qdv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbOe QaG Qao QbMs QbJ2 Qxe QJ QZE QcK QbEr QT QbEs Qdj QZ QOl QE7.
Open Scope N_scope.
Local Opaque evaluate.
Import Q5S Q1p QbOe QZE QaI.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,YE en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya0 en Ycy entry ->Yfz9 en msg/\Yftq entry.
End Qdv.
Module QbQc.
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
Import Qaa QqR QcT QJg Qrl Qao Qpx QJ Qaf QN QT Qj6 Qyv SiteTracker Qco Qro Qq7.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a&&ev_stores_avoid_handles_buf se b|While _ b=>ev_stores_avoid_handles_buf se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b|Store dst value=>match YjY dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((48<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma Yg3H {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_buf se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFB _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGa(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGa(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydh2 se s _ key Shape);intros x Apart.
rewrite Yg7 by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFB se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg3I {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_buf se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg3H a u b t se' Ok Exact Edge).
Qed.
Theorem Yg3J {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start(Store dst value)s ->YjY dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yg3I root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydgv se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:forallb(fun item=>negb(Y1W(fst item)) ||ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y1W].
Local Lemma Yg3K {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y1W f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _(Qro.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QEL Q8o.
Theorem Yg3L {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->YjY e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YDx caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd8s u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YOX body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(Yg3J body(set_locals ls(dec_clock caller))u(params f)e value offset v(Yg3K caller f args body ls rt Code(YeQH f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YJ body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeQI caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Yg3J b(set_locals als(dec_clock s))u(params g)e value offset v(Yg3K s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHV;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbQc.
Module QnL.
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
Import QJg Qrl Qao Qpx QJ QN QT Qj6 SiteTracker Qco Qro Qyn Qbz Qaq.
Open Scope N_scope.
Import Qayf QEL.
  Import QPW QbQc.
  Definition Yg3M(ev a:word 64) :=YeQh ev a \/(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem Yg3N {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->Yg3M ev a ->YjY e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeQi caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Yg3L caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem Yg3O {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpI f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->YjY dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Yo8 a s pc ls0) ->Yo8 a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQF summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQJ caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(YjY e)as[offset|]eqn:Place.
*exact(Yg3N caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkE _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YZN.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qyn QFL QAw Qayg Qp6 QdH QfH Qea Qao Qbz Qco Qo0 SiteEm QJ QN QT.
Import QKl.
Local Example buffer_read_quiet:YeV(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3P {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->Yzt f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Yo8 a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeQk s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold Yzt in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQV s t f args body ls rt r Code Heap Entry Run a).
- apply(YGs s f args body ls rt a Code Entry).
exact(YeQf s f args body ls rt scratchStart rs(Ysh _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Ysh in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGs s _ args body ls rt a Code Entry).
exact(Ydi6 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGs s _ args body ls rt a Code Entry).
exact(Ydi7 s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(Ydi9 s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeQW s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YwE in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QnL.
Module QbQd.
Import QPW.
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
Import Qgp Qym QZB QAw Qj6 QDZ QLl Qrl QuT QEL QKl QKP Qyn Qao QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBX QnL.
Local Example batch1_call_check_bf:forallb(fun r=>YTD isW1(Qgp.bodyof r)(rootS r)Yzt)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_bf:YTD isW3(Qgp.bodyof b2R)b2S Yzt=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3Q r:In r closed ->YpI r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem Yg3R input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qgp.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->Yo8 a caller(Qgp.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg3Q r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVk input ctxt initial k site caller r args(Qgp.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3O isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(YdhI isW1 wreq1 spT _[]scratchStart(Qgp.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(Ydws r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ydwr r Batch)).
- exact(Ydwt r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YUP isW1(Qgp.bodyof r)en(rootS r)Yzt b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YDx caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydwu r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg3P s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem Yg3S input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qgp.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->Yo8 a caller(Qgp.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpI b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVk input ctxt initial k site caller b2R args(Qgp.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3O isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qgp.bodyof b2R)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfDw).
- exact(YfDx scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YUP isW3(Qgp.bodyof b2R)en b2S Yzt b be p s f actual(proj1 Map)batch4_call_check_bf At Called Summary)as Standard.
pose proof(YDx caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfDy scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg3P s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbQd.
Module QbQe.
Import QPW.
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
Import QCq Qgp QAw Qj6 QLl Qrl QuT QEL QKl QKP Qyn Qao QbBY Qyv Qch Qav QY QdH QG QJ Qaq Qaf QN QT QaP Qpx Qo0 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBZ QnL QbQd.
Local Definition Yg3T f:=memb f(strlit "divmnu"::dvC).
Local Definition Yg3U(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:forallb(YaG Yg3U Yg3T)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition Yg3V f:=Yzt f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:forallb(fun r=>YTD isW1(Qgp.bodyof r)(rootS r)Yg3V)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3W r:In r closed2 ->YpI r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem Yg3X input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qgp.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->Yo8 a caller(Qgp.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg3W r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVk input ctxt initial k site caller r args(Qgp.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3O isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(YdhI isW1 wreq1 spT _ statT scratchStart(Qgp.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(YdxG r Batch)).
- exact(YdxI r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YUP isW1(Qgp.bodyof r)en(rootS r)Yg3V b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg3V in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDx caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxJ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg3P s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YGs s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(YjY de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qgp.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yg3N caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YZN.
pose proof(Ydxd r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yg3U Yg3T bd=true).
{ exact(YeL _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaS _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yi6 a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yi6 a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfE7 input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yi6 a(memory s a))Fits Own).
Qed.
End QbQe.
Module QbQf.
Import QPW.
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
Import Qym Qgp QAw Qj6 QLl Qrl QuT ShaEffect RmdEffect QdH QEL QJg QKl QKP Qyn Qao QG QJ Qaq Qaf QN QT Qo0 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBW QnL QbQd QbQe.
Local Definition Yg3Y:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:forallb(fun f=>Yzt f||memb f Yg3Y)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_bf:forallb(fun r=>forallb(fun f=>YeQl isW3(Qgp.bodyof r)(rootS3 r)f(fun _=>false))Yg3Y)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma Yg3Z f:isW3 f=true ->Yzt f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f Yg3Y.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Ysh in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Ysh;exact Other.
- apply Ysh in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma Yg3a r:In r closed3 ->YpI r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3b input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qgp.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->Yo8 a caller(Qgp.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg3a r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVk input ctxt initial k site caller r args(Qgp.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(Yg3O isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(YdhI isW3 wreq3 spT3 _ statT scratchStart(Qgp.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YePn r Batch)b be de dv s dst v At Raw Address Value).
- exact(YePp r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(Yg3Z f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDx caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YePq r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg3P s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRI r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRJ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YeQn isW3(Qgp.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbQf.
Module QbQg.
Import QPW.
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
Import Q8q Qgp Qym Qj6 QGt QbBd Qrl QEL QJg QKl QKP Qp6 Qyn Qao QG QJ Qaq Qaf QN QT QY Qo0 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import Q92 QnL QbQd QbQe QbQf.
Local Definition Yg3c f:=Yzt f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:forallb(fun r=>YTD isWB(Qgp.bodyof r)nSB Yg3c)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3d r:In r closed5 ->YpI r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma Yg3e {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition Yg3f {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->Yo8 a s body ls.
Theorem Yg3g input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qgp.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qgp.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->Yg3f s actual body als art a) ->Yo8 a caller(Qgp.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(Yg3d r Batch)as Name.
assert(Mark:YNB site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfEl input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qgp.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(Yg3O isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qgp.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(YfDz r Batch)Room(okH5 _ _)(sok5 _)(YfE0)).
- exact(YfE1 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YUP isWB(Qgp.bodyof r)en nSB Yg3c b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg3c in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDx caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfE2 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yg3P s f _ bd als art ev a rs Cs Standard(Yg3e s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfEm input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfE2 r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Yds s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbQg.
Module QbQh.
Import QPW.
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
Import QEg QIe Qgp Qj6 QGO LinRel QEL QJg QKl QKP Qp6 Qyn Qao QFL QdH QfH Quk QLl QyF QDC QJ Qaq Qaf QN QT QG Qo0 SiteEm Qrl QU QuT.
Open Scope N_scope.
Local Opaque evaluate.
Import QAA QnL QbQd QbQe QbQf QbQg.
Local Definition Yg3h f:=YeQS f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:YTD isWR(Qgp.bodyof mR)rS Yg3h=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_bf:YpI mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_bf:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:YeV(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma Yg3i {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma Yg3j {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUl scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(Yg3i _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(Yg3i _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQ6 vs j 1%Z[]len AtL),YeQ5 in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma Yg3k {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma Yg3l {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQM _ _ Shape).
Qed.
Local Lemma Yg3m {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(Yg3k _ _ _ Args).
exact(Yg3l s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma Yg3n {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUl scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yo8 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg3m s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Yds s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Yds s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(Yg3j s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGs s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeP(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.
Local Lemma Yg3o {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUl scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yo8 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg3m s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Yds s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Yds s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(Yg3j s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGs s _ _ _ ls rt a Code Enter).
refine(YcO0(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.
Local Lemma Yg3p {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUl scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yo8 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg3m s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Yds s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Yds s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Yds s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)as(total&_&_&Length).
destruct(Yds s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)as(off&_&_&Offset).
pose proof(Yg3j s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_bf Enter Run Flow)as(ret& ->).
pose proof scratch_word_bf as Narrow.
destruct(YbVI(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition Yg3q(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition Yg3r {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yg3q vs scratchStart ->Yo8 a s body ls.
Theorem Yg3s input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qgp.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a -> @Yg3r HostMemory.HostMemory a ->Yo8 a caller(Qgp.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVk input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_bf Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Yg3O isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qgp.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQ2)retsR_sound rrelR_sound).
- exact(YeQ3 scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkE isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YUP isWR(Qgp.bodyof mR)en rS Yg3h b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQ4 scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold Yg3h in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQV s out f actual bd als art r Cs Heap Enter Run a).
+apply Ysh in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDx caller mR args _ ls rt ev Code modular_portable_bf Entry Active _ _ AtSite)as Current.
exact(Yg3P s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(Yg3p s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg3n s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg3o s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(Yg3l s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQ7 scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbQh.
Module QoS.
Import QPW.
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
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qrl Qcl Qag Qao QG QJ Qaq Qaf QN QT QY Qj6 Qch QaP QaU Qo0 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh.
Local Definition Yg3t:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:forallb(fun f=>memb f Yg3t)YeOD=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3u f:YpI f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YpI;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Ysh _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold Yg3t in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_bf:Ynd(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg3v input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem Yg3w input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args YhM ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->let en:=set_locals ls(dec_clock caller)in @Yg3r HostMemory.HostMemory a ->evaluate(YhM,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yg3v input ctxt initial k Decls)as C0.
pose proof(YJ _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)YhM en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YBk _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)as Preserve.
pose proof(YfDv en t r(Yi6 a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaj _ _(proj1 active_writer_table)YhM en p s Code Preserve At));exact Active. }
pose proof(YJ YhM en Code p s At)as Cs.
pose proof(Qch.entry_body s f actual bd als art Cs Enter)as ->.
destruct(Yg3u f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yg3R input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yg3X input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yg3b input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yg3S input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(Yg3g input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfFd input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yg3s input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
  End QoS.
Module QbQi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT QY Qbm Qgk QUQ Qmx Qao Qag Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbSc f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Ye9(Ymo YbSc)dispatch_cell_callee Yk5=true.
Proof. vm_compute;reflexivity. Qed.
Import QPW QnL QoS.
Theorem Yg3x input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yk5 mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->evaluate(Yk5,mid)=(r,last) ->YaZ r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yea Yk5 mid P Yk5).
{ refine(Yzj _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Ygj _ YbSe p Q s t rr(YJ _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YJ _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSe _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YhM,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YhM ls rt)by(exists vs;auto).
split.
*pose proof(YBk _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ynd(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(Yg3w input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y3M a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QbQi.
Module Qo6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu QdD QG QJ Qaf QN QT QY QaU QUQ Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam Qjz QZ Q9b.
Local Opaque guestAst.
Import QPW QnL QbQi.
Theorem Yg3y input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg3M ev a ->Yj en ev 112=panSem.Word msg ->YiO en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YJ _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd88 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yayr en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YYD en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Yvw Yk5)(YD1 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yk5 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(Yg3x input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qo6.
Module QuE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QLQ QXG Qcn Qer Qam FrameIterationWork QbU QaF Qa5 Qbd QS3 QlQ QT.
Open Scope N_scope.
Definition Yg3z x:=negb(x=?86) &&negb(x=?87) &&negb(existsb(N.eqb x)YfSI) &&negb(x=?81).
Definition Yg40:=List.filter Yg3z YfSX.
Example funded_residual_bytes_checked:Yg40= [32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold Yg40;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Definition Yg41 {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w b)) /\ List.In(w2n b)Yg40.
Local Lemma Yg42(test bank:N->bool)x:x<256 ->bank x=false ->test x=true ->List.In x(List.filter test(List.map N.of_nat(List.filter(fun i=>negb(bank(N.of_nat i)))YAJ))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.
Lemma Yg43 {F}(s t:state 64 F)j:after_mload_cases s t j ->YbE s t j \/Yg41 s.
Proof.
intros([Clean|([Clean|(pc&b&Pc&Fetch&Bad&J&Ji)] &NoAr)] & [Clean0|NoLoad]);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(Yg42 Yg3z YqV(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YfSI=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybg(YaX s)pc)Yar=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yg3z;now rewrite J,Ji,A,L.
Qed.
End QuE.
Module Qpm.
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
Import Qlp Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh QND QkA QRV Qcj QqS Qcs QxX QhF QaM QRm Qdu.
Import Qoj QaH Qaa QaG SiteTracker QbO QY QwG.
Import Qxp QUQ QPW Qag Qcl QhK QZ QT Qao Qam Qai Qob Qaf QJ Qab Qcf QG Qjd Qjt QQ Qah Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qai Qaf QJ QY QG QZ Qao QaG QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qcf Qab QbO.
Import Qjd SiteTracker.
Import Qjt Qaa QjS QaG QQ QaH Qdu QG QJ Qaf QT QY QUQ Qao Qag Qcl Qam QZ Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qcl Qag Qao QG QJ Qaf QT QY Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qaa Qob Qoj Qo6 QoS QjS Qjt.
Import QRm.
Open Scope N_scope.
  Theorem Yg44 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall s t ev,reached QG.entry_call start preparation s ->YE s ev ->lower<=clock t ->evaluate(preparation,s)=(None,t) ->Yf98 s t ev) -> (forall s t ev,reached QG.entry_call start Yce s ->YE s ev ->lower+1<=clock t ->evaluate(Qcf.start_call,s)=(None,t) ->Yf98 s t ev) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4m head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcMG _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
destruct(Ybdb start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybdc start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ydey input ctxt s0 k lower s D U P Site ltac:(lia))as(child&r&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Bank).
pose proof(YMz s post(YJ _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybl _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yap _ _(proj1 active_writer_table)(Qcf.start_call,x)(YJ _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yap _ _(proj2 active_writer_table)(Qcf.start_call,x)(YJ _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YE in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as<-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbS _ _ _ _ _ _(YdJ z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Fields:Yf98 s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YE;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(YetK child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yo in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(Ydxs start head(proj1 M)At)as(r0&R0&fp&top&Fp&Top&Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as<-.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head _(prefix_entry head)))as Loop.
destruct(Yma start _ Yb7(lower+1)M(Yab _ _ _ D)U P eq_refl Loop Time)as(h&f&sp& (_&Fp' &_) &_&_&Floor&_);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as<-.
split.
- apply(Yf95 s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b&cap&top0&B&C&_&_&Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj s child i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.
    End Qpm.
Module Qtq.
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
Import Q1p QbQH Qkh Qg1 QG Qmo QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst baselineSubmission YXy.
Import Relations.Relation_Operators.
Import QSY Qbr Qa5 FrameIterationWork QaG Qbv Qh7 Qer Qa3 Q3M QaR Qyb QaI.
Definition Yg45 {F}(x y:state 64 F):=Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y).
Definition Yg46 {F}(start target:state 64 F):=exists head before after,reached QG.entry_call start driver head/\Qbr.driver_prefix head before/\ Yg45 before after/\Yan Yaq after=true/\ 31<=YfLj before/\YfLj after<31/\ clos_refl_trans _ Yg45 after target.
Definition Yg47 {F} root(start:state 64 F)credit:=forall s t b price n,let e:=opcode_returned b price in reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->YsQ(dec_clock s)t e ->YayQ e ->YeY s n ->2^64<=n<=credit ->Yg28 s t -> (exists ev,YE s ev/\w2n(Y8(memory s)ev 64)=18446744073709551615) ->Yg2A s b ->Yg46 start s ->exists m,YeY t m/\m<n.
End Qtq.
Module QbQj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbJ8 QaQ Qaxc Qhl Qdo Qc9 QJ Qaq QG Qhk QaC Qbk Qa0 QaT QaK.
Open Scope N_scope.
Definition Yg48 {F}(start:state 64 F):=forall en site s xs b ls rt,reached QG.entry_call start YaL en ->reached YaL en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,YZ call bs tx msg fence first owns/\ (forall ev tab key,YEK call warm_addresses ev tab key ->Yao call msg 152 tab).
Theorem Yg49 {F}(start:state 64 F):Yg48 start ->Yf9c start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs&tx&msg&fence&first&owns&Tables&Address).
set(call:=set_locals ls(dec_clock s))in*.
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_).
assert(Slot:YeJN call bs tx msg tab).
{ destruct field.
- destruct At as(G&Dom&Slot&_);rewrite B in G;injection G as<-.
exists bs,(block_rows++[YaJ]),YaJ;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(YfiU call bs tx msg fence first owns tab Tables Slot)as(top&r&Ptr&Fit&Id&Ready&_).
exists top,r;auto.
Qed.
End QbQj.
Module QbQk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfx QZE Qao QG QQ QT QJ Qab QFK Qxe Qai QaI Qaj Qac QcK Q1p.
Open Scope N_scope.
Import Qa9u Qbq QSk QBb QCX Qfx Qas Qao.
Example opening_arena_check:arena_check(YqS YbQo(strlit "frame_new"))YfJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->Y7 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7M start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvQ _(YaD9 YbQo(strlit "frame_new")YbQp)YfJ opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaH;rewrite(f_equal snd Same:globals en=globals prep).
change(YaH(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QbQk.
Module Qm7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfx QZE Qao QG QQ QT QJ Qab QFK Qxe Qai QaI Qaj Qac QcK Q1p.
Open Scope N_scope.
Import Qa9u Qbq QSk QBb QCX Qfx Qas Qao.
Example opening_arena_check:arena_check(YqS YbQo(strlit "frame_new"))YfJ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yx en=Yx prep ->Y7 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd7M start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(YvQ _(YaD9 YbQo(strlit "frame_new")YbQp)YfJ opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaH;rewrite(f_equal snd Same:globals en=globals prep).
change(YaH(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End Qm7.
Module Q5P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf Qcg QlT Qvn QvB ProtectedGlobal Qqq QjM Qaz Qbw Qav.
Import Qbz Qke QiY.
Import panSem.
Import Qad QN QjM Qbw QQ QT QJ Qaz.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Import ProtectedGlobal.
Import QaN Qas Qva Qav Qlq QG Qke Qaq Qcg Qvn QlT QiY QsY QBE Qsu Qbw QvB Qy8 QfT.
Import Qaf FrameIterationWork Qa5.
Import QBf Qai QBF QCt.
Import SourceSemantics.
Import QT QN QjF Qaz QbJ QrT QlW Qao Qa6.
Import MessageFields QjM.
Import alignment.
Import QGW QQ Qas Qad.
Import extra.
Import finite_map alist.
Import QJ Qaf Qav QIH QJd QG Qbg QaI QXw Qbb QT Qaz Qao QN QQ Qa6 QuP QbY.
Import Qcj QaeJ QaF QiY.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yg4A(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release") |_=>false end.
  Definition Yg4B:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QXw.YB6).
Example fp_family_table:forallb(YaG Yg4A Yg4B)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Yg4A Yg4B Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Definition alloc_site(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "frame_mem_alloc") |_=>false end.
Example alloc_site_checks:forallb(YaG alloc_site YmP)(functions guestAst)=true/\ forallb(YaG alloc_site YjP)(functions guestAst)=true/\ excludes_site alloc_site YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg4C {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
destruct alloc_site_checks as(A&B&C).
apply(Yld alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Definition Yg4D(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Yg4E floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Yg4D floor g ->Yg4D floor h.
Proof. intros E(fp&Fp&L);exists fp;rewrite E;auto. Qed.
Lemma Yg4F floor g h:(forall k,List.In k YJy ->FLOOKUP h k=FLOOKUP g k) ->Yg4D floor g ->Yg4D floor h.
Proof. intros Eq;apply Yg4E,Eq;right;left;reflexivity. Qed.
Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site Yg4A Yg4B root=true.
Hypothesis RootSafe:Yq2 root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s.
Lemma Yg4G(s:state 64 F)p f args:reached root en p s ->YN p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaS Yg4A Yg4B fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yg4A]in Good;rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma Yg4H p s q u:reached root en p s ->YbLM p s q u ->YZw(Yg4D floor)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YJ _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLN in Ex;rewrite D in Ex;pose proof(Yb2J _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Yg4E floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaz9 in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YJy)by(right;left;reflexivity).
exact(Yaz7 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(Yg4G s p _ args Site Here(or_introl eq_refl)).
- apply(Yg4E floor(globals s));[|exact Ord].
refine(YvL _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Yg4E floor(globals s));[|exact Ord].
refine(YvL _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd8 _ _ _ _ _ _ _ _ YzO Look)as(n&_&N& ->).
destruct(Yy4 n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
apply(Yg4E floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(Yd8 _ _ _ _ _ _ _ _ Qaz.release_lookup Look)as(w& -> &W& ->).
destruct(YaCu _ _ _ s t w v Look Run)as(G&_).
apply(Yg4E floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) & (O1&O2&O3&O4&O5&_)).
destruct(YdGR(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_&_&G&Le&_).
destruct Ord as(fp0&F0&L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as<-.
exists(Yac fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(Yg4G s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma Yg4I x:reached root en(fst x)(snd x) ->Yq2(fst x) ->YZw(Yg4D floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLC YJy(Yg4D floor)_ lower p s(YJ _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Yg4F;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YbLP p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YN0 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Yg4H _ _ _ _ Site Writer).
Qed.
Theorem Yg4J r t:evaluate(root,en)=(r,t) ->Y9T r ->lower<=clock t ->Yg4D floor(globals en) ->Yg4D floor(globals t).
Proof. intros Run Ok Low Init;exact(Yg4I(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.
Example dispatch_directly_safe:Yq2 Yz.
Proof. intros k In;vm_compute;reflexivity. Qed.
  Theorem Yg4K {F}(en t:state 64 F)floor lower r:code en=Yi -> (forall p s args,reached Yz en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s) ->evaluate(Yz,en)=(r,t) ->Y9T r ->lower<=clock t ->Yg4D floor(globals en) ->Yg4D floor(globals t).
Proof.
intros C Ar;exact(Yg4J Yz en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q5P.
Module QbQl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qa6 QDw Qhv QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 Qzs.
Import Qa3 QnV Qa6.
Import ProtectedGlobal Qau Qa7.
Import QK1 QaN QIs QCE.
Import QT Qfx QaI QJ QaR Qab.
Import Qao FrameIterationWork.
Import Qj5 Qa5 Qer QcM Qbr Qhv.
Import finite_map alist.
Import extra.
Import QT QJ QO2 QPC Qof Qsu QbJ Qao QBm.
Import list.
Import Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3.
Import Qkh QbF Qgi QbO.
Import ProtectedGlobal.
Import Qke QiY QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QaI Qbb QT Qao Qa6 QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yg4L {F}(start s:state 64 F):YbX start s ->YbX start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
destruct(YWY start s(dec_clock s)root stack ev rec tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.
    End QbQl.
Module QbQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa QaA Qap Qcn Qa6 QDw Qhv QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qas Qa5.
Import SourceSemantics.
Import QIV QC1.
Import panSem.
Import QbF Qas Qao Qaa Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qa6 QlW.
Import Qaa Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 Qcn Qzs Qn2.
Import Qa3 QnV Qa6.
Import ProtectedGlobal Qau Qa7.
Import QK1 QaN QIs QCE.
Import QG QT QQ Qfx QaG QaI QJ Qap QaA QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QHQ Qas QC1 Qj5 Qa5 Qer QLQ QuZ QEr QbI QX3 QcM QXG Qbr QlQ QIV Qhv.
Import finite_map alist.
Import extra.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm.
Import list.
Import QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3.
Import Qkh QLQ QbF Qgi QEr QbO QX3.
Import ProtectedGlobal.
Import Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI Qbb QT Qaa Qao QQ Qap QaA Qa6 QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qas Qnc QHQ QlQ QuZ QLQ QbI QEr QXG Qet.
Import Base.
Import QG QQ QT.
Import QaG Q8S FrameIterationWork Qer Qcn Qgi QbZ QaI Qap QaA Qao Qas.
Import QRx.
Import QuZ QLQ QEr QXG QE5 QCO QX3 QlQ.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg4M {F}(start s t:state 64 F):YbX start s ->evaluate(YR,s)=(None,t) -> (forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL s t ev rec) -> (forall ev,YE t ev ->Yad t ev) -> (forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YbX start t.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Run Obs BufT Mono.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Obs ev rec Live Fr Gap)as(Next&Keep).
destruct(YWY start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfDe s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yfyn s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Lemma Yg4N {F}(s t:state 64 F)j:YbE s t j ->YrS s t j.
Proof. intro C;unfold YrS,YfTG,YfTF,QXG.after_mload_cases,YfSK;repeat split;left;exact C. Qed.
  Theorem Yg4O input ctxt s0 k x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped(dec_clock x) ->YbX start(dec_clock x) ->Y7(dec_clock x) ->evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j -> (forall ev,YE y ev ->Yad y ev) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YfDZ(dec_clock x)y j -> (YrS(dec_clock x)y j ->YbX start y) ->YbX start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in*.
assert(T:(forall ev rec,YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdL s y ev rec) ->YbX start y)by(intros O;exact(Yg4M start s y Bh Run O P1 P2)).
destruct(classic(YfJP s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YfJQ s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbE s y j))as[Cl|NC];[exact(Res(Yg4N s y j Cl))|].
destruct(classic(YfSJ s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(YfSL input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfSK s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfSN s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YfSO s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~YfSM s).
{ intro MF;apply NPM;apply(YfT6 s);[|exact MF].
exact(YdcD(dec_clock s)s eq_refl(proj2(Yfys start s Bh))). }
destruct(classic(YfTE s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(YfTD false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(YfT8 true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(YfTD true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Yg1q s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg1r s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
    End QbQm.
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
Import Qhz Qlp Qb8 QbK Qaw QdJ QaI Qa5 FrameIterationWork.
Import Qu3 QfP QaR Qbr QLY Qkh QND QkA QRV Qtn Qcp Qcj Qas QqS Qpj Qcs QxX QhF Qhx Qef Qbn QSk QbN QaM QRm Qap QaA Qqh Qf0 Qw5 Qaj Qee Qaz QMb Qzi Qdu Qbm Qbf QcY Q21 QaJ QbD QgM QbOd QU.
Import Qoj Qhg Qnb QaH Qaa QaU QbL QaG SiteTracker QbO QY QNp QwG Qc1.
Import Qxp QUQ QPW Qgk Qag Qcl Qco Qch Qlw QhK Qak Q2N Qzj Qd3 QTU QZ QT Qea Qao Qam Qmx Qai QdD Qob Qdy Qaf QJ Qab Qcf Quq QN QG Qi7 QZU Qjh Q9Q QbMm Q0l Q6C Qb4 Qqz Qdj Qcc Qjd Qjt Qkk Qc9 Q1n Qhk QQ Qah Qac Qaq QuR Qkp Qjz Qng QjS QcP.
Import Base.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A Qod Q94 QZ Qao Qbn QaG QdD Qzj QjS QcX QcK QcP QAl QcQ Qaj.
Import Parameters.
Import extra.
Import QS8 Q5F Qbj Qdy Qc9 QuR Q1p Q3G QZE QRI QRt QcK Qco Qxe QuA QFK QOl Qa6 Qaw.
Import QlV Qdv QZU QoZ QdH QbE7 QbB3 QbB0 QAA Qea Qjh Qyn QfH Qo0 QdX Qav Qi7 QbB2 Qai QcH Qcf Quq QcP Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Q6T Q2N Q0I Qzi Qjt Qaa QjS QaG QQ Qlw Qd3 QbL QcT QaH QaW Qap Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT Qaq QY QaU Qbm Qgk QUQ Qmx Qao Qag Qcl Qam Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qyn Qrl Qj6 Qch Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qmx Qob Qoj Qo6 QoS QjS QlV Qi7 Qjt QRm Qlu Q6T QdY Qhz QoV.
Import Qfx QtW Qcf QjJ QJS QaD Qaz.
Import Qr8 QjO QaB QL2 QL6 QqU QdI QdN QLL QyR QvS QaL Qmf QGm QrA QUx QHQ Q3o Q3v QX0.
Import Q1X QbO QfP QbEO QUB QE5.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qao QaG Qll QaI FrameIterationWork QJ Qab.
Import QmE QaC Qdi Qbs QQ Qag ProtectedGlobal Qco Qae Qad QY.
Import Qds Qhj Qam Qe0 QlD Qmn QmB QdO QZ Qaa Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 QaU Qac Qh9 Qfu QeR Qmd QfX QbL QaF QnH QaA Qap Qbm Qaj Ql2 QmR Qef QkO QEH QKE QpR QCk Qur QyG QzM QaH Qd3 Qcl Qqh Qcp QDK Qcc Qbn Qtn QLv Qcn QbU Qa6 QQZ QDw Qu3 Qhv QtQ QbZ Qwf Qa3 QbF Qf0 Qea QNb QPa Qgi Qkh Qfb Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas QLw QSa Qu5 Q5t QC1 Qj5 QLY Qa5 Qb4 Qkx QuR QWh Qcj QbR Qer QxG Q9a QxS QAi Qg3 QVO QcX QfS Qh7 Qb6 QcH QxY QbEF Qjb Qot QIV QiA QyI Q4Q Qk8 QbK QbEG QbEH QbEI QTQ QbEJ QbEM QLQ QuZ QwR QlQ Q2d QRn QbI Qp3 QaJ QbQC Qnh QuE Q3M QXG QAD Qpm Qtq QbQR Q5S QdE QbQj Qc9 Qai Ql0 QX3 QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qua Qss QC5 Qu3 QcH QfP QAi QlV Qdy Q3G QbQH QbQI Qb4 QbQJ Qtx Qkh Qkx QbQG QfZ Qg1 Qg4 Qmo Qhf Qpc QdL Qb2 Qb6 QbQk Qdv Qm7 Qrt.
Import Q1p Qfx Q0l Q1X QZE QcK Qc9 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdD Qqz Qhk QOl QFK Qx4 Qxe Qw6 Q0o Q93 QNA QEj QNo Qaq QTl Qne Ql0 QXG QuR QE5 Qai Qdj Qco Qaf QuA QRt QRI Qag Qcl QX3 QEr.
Import QaG Qaj Q8S Qnh QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qea Qas Qbd.
Import QmI QCO QdE.
Import Relations.
Import Qrf QSY Qbr QCO Qai QcH QaJ Qcs Qp3 Qa5 FrameIterationWork QU QaG Qaa Qbv Qh7 Qer Qa3 QY Qac Q3M QZ QaR Qb8 QbK QmI Qyb Qx9 QaI.
Import Qtq QIV QC1 Qb4 QfP QC5 QB8 Qu5 QbR.
Import panSem.
Import QQL Qbv Qu5 QB8 QbF Qas Qpj QcP Qef Qtn Qao Qaa QZ Qa3 QaH Qab QNb Qcp.
Import lemmas.
Import QT QN QU Qkj Qub QQ QME QJz QaZ QaY Qlv QtD QdP.
Import asm.
Import QPv QpB QeH QBX Qm3 Qnq QpG Qbq Qp5 Qbu QoO Qmb QbQ Qap QaA Qbe Qa1 Qax QeQ Qam QaH QaM Qa6 QlW QsH.
Import QiN QZ Qaa QjM Qas QhP QjF QaO QfC.
Import alignment.
Import Qr6 Qcl QEN Qjk Qsu Qco QuV Qcw.
Import QP5 QSl Qef QkD Qe8 QaG Qds.
Import QK4 QYf QEH Q9m QW8 QqU QgB Qh7 FrameIterationWork Qcn.
Import Qye QdQ Qfd QcE QfK QeR Qbm QaB Qbc Qql QFR QSd QT8 QA9 Qzs Quz Q9K QrP QTh Qbz Ql8 Q7x QbA6 QR9 QbA4 QVa QSB QC0 QTA QbA5 QCh QBl Qus QdY QWn Qn2 QUV QbAB Qi0 Q7o.
Import QKU QrA Qai Qap QaA QT QN Qqy QgT Qam QaY QU QQ QZ QiN Qc2 Qao Qa3 QzO QEY QnV QkN QaM QaH Qa6 QaZ QaO Qpa Qsp QmO Qa1 Qaz QeQ QBY Qld QsO Qcz QcY QE9 Ql5 Qbn Qa4 Qba Qax QeC QcW Qfv Qlm Qak Quc Qvz QFZ QGl Qaf Qac QY Qas Qbv Qcq Qib Qah Qaa QgE Qjm QbL Qox QG QbK QJ QFy QqG QuB QHW QGT QFI Qae Qcc.
Import Qa2 Qc1 QpT Qk6 Qcp Qbi Qbj QzY QFS QGL QdI Qi5 Qb1 Qjq QGK Qag ProtectedGlobal Qau Qa7 Qgg QcI.
Import QJL QdN QEA QKF Qhg QLb Qee QnD QK0 Qmf QzT Qab Qaj QK1 QjG QfE QEO Qqr QlC QaN Qbp Qkm QIs Qcd Qp0 QHk Qaq QbD QCE QF0 QLk QIk QQH QiP Q4W.
Import QR3 QC1 QbI QcM QXG Qbr QlQ Qkx QIV Qhv.
Import finite_map alist.
Import QN QT QJ Qaf QU Qyt QaO QbH QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK QQ QGv QRH QbL Qcw Qr6 Qc1 Qbz Qco QuV QFl QgZ Qj5 QUU Qjk QEN.
Import QdJ Qbo QY Qa5 FrameIterationWork QtV.
Import QnE Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas Q2f Qpq QmT QjR QuM Qsl Qjf QbX QHc QAN Q4c QtU Qs7 Qe7 Qe9 Qs3 Qje QjX Q5m QTI QT6 QpM Qgl Q51 Qkw Q5J Q6o QSX QVC Qak QbQ QZd Q7g QW6 Qoa.
Import Qa5 FrameIterationWork Qvv QyQ QZ Qbe QaR QfC.
Import QAX Qh7 Qa3 QfQ Qhh Qyb QRz QbR Qb5 Qpt QtH Qmz QFH QnE Q6x Qb4 Qgi QX3 Qnc.
Import Qaq Qaf Qcg QlT Qvn QaEv Qk5 Qdj QvB ProtectedGlobal Qqq QcP Qmw QAP Qlu Qav.
Import Qbz QY QaJ QYq Qke QiY QdX Q8h Qad Qax QN QU Qes QpC Qa1 QjM Qbw Qdd Qbq QQ QT Qfz QaB Qnt Qgt Qlx QoH QjU QJ Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qap Qbu Qi2 Qaz QeC Qep QhO QoK.
Import alist.
Import panProps.
Import Ql4 Qqj QoY Qgn QcZ Qo1 Qsv Qsr QfW QaY Qlx QdB Qc8 QmY Qaj Qi8.
Import Qf1 Qrs Qrk QpA Qpw QsK QsU Qt6 QsZ Qs4 Qsh Qs1 Qk7 QtK.
Import QrC ProtectedGlobal QnC QfY Qa2.
Import Qs0 Qrg QkS Qoz Qqw QsE QqX QaN Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd Qbo Qan QlJ Qcm Qlq QoP QcS Qah Qaw QbH QmK QmV Qke Qaq Qci Qcg QgF Qvn QlT QsY QBE Qsu QkP Qbw QvB Qag Qvw Qy8 QAP Qmw QaJ QfT Qa5 QBf QAr QbG QBF QCt QCR QjF QbJ Qep Qfr Qwa QrT QaO Qc1 QlR QlW QxK QeQ Qkl QBS Qfu Qwn.
Import MessageFields QjM.
Import QQ9 QmX QGW Qys.
Import Qad QYR Qaf Qav QbN QIH QaV QJd QG QdT Qb2 Qbg QPM Qdj QaI QXw Qc7 Qbb QwB QT Qax QU Qaa Qaz Qao QaB QN QQ QdA Qam QaH QaM Qap QaA Qhc Qa1 QaK QZ Qa6 Qos Qe0 Qy2 Qy5 QuP Qc2 QgP Qbd Qej Qlg QbY QoB QaeJ Q1u QiY QaF QpO QcE QcX Qab QbU Qrh QaZ.
Import FrameIterationWork QnE.
Import QJ QY QbB Qbc Qyy Qai QaW Qas Qnc Q5P Qcj Qcs QjO QHQ Qkx QU6 QUS QOr QLH QyS Qlk QWk QRn QbI QkT QGg QFO QSY Qet Qbv Qcq QRx QEy QvN QwR QlN Qus QM4 QvS QbQl QuZ QLQ QEr QXG QE5 QCO QX3 QlQ.
Import QbQm Qr8 Qk8.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Yg4P {F} root(start s t:state 64 F):panSem.code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybq mid/\evaluate(Ye2,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybq,mid)=(None,fin) /\t=YcU s fin(strlit "done")) \/ (exists pc u,let call:=Ybg(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Ykr s u pc).
Proof.
intros C At E;destruct(YbMR _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya1 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start Ye2(YaX s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMS _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaD YF Yz(Ybg(YaX s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)u n C Call N);unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaD YF Ybq last)as(j&J);destruct(YahV _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Pc|auto].
Qed.
Theorem Yg4Q input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j -> (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~YrS(dec_clock x)y j -> ~(YdcC a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YGY a ->YGY u) -> (YrS(dec_clock x)y j ->YbX start y) ->YbX start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YrS(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbE(dec_clock x)y j)by(intro C;exact(NAS(Yg4N _ _ _ C))).
destruct(Yg4P _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YE y ev ->Yad y ev).
{ assert(Live:YGY(dec_clock x))by exact(proj2(Yfys start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YGY y).
{ subst y;set(a:=Ybg(YaX(dec_clock x))pc)in*.
pose proof(YdcD(dec_clock x)a eq_refl Live)as La.
destruct(YTW a u Body)as(op&Fetch);apply(YdcD u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(YdcC a op))as[C|Bad];[exact(YdcE a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcA a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
exact(YdcM(w2n op)(YaY a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YO3 a _ ev rec eq_refl Stack)Call Flow).
- exact(YdcJ(w2n op)(YaY a(w2w op))z ev rec r Sw eq_refl Ma Fr(YO3 a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' &rec' &_&_& (Sy&Bf)).
unfold YE in Ev;pose proof(proj1 Sy)as Ev';unfold YE in Ev';rewrite Ev in Ev';injection Ev' as<-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Yfyr start(dec_clock x)y j Mi(Yg4L start x Bx)Arena Run W P1 P2(fun Un=>Yg4O input ctxt s0 k x y j D Inside Mi(Yg4L start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.
  Definition Yg4R {F}(start:state 64 F)lower:= (forall head x y j pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~YrS(dec_clock x)y j -> ~(YdcC a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YGY a ->YGY u) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem Yg4S input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4R start lower ->Yfyu start lower.
Proof.
intros D start U P(OtherB&Short)head x y j At Past On Run Next Cut Bx W.
exact(Yg4Q input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.
Module Qpy.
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
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qcj Qcs Qap QaA Qdu.
Import Qoj SiteTracker QbO QY QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qac Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QJ QY QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QY QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QjO QvS QHQ.
Import QbO QUB QE5.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qam Qfd Qac QeR QaF QaA Qap QCk QbU Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qcs Qbr QG Qaw QaR Qah Qj5 Qa5 Qcj Qer QLQ QuZ QlQ QAD Q5S Qai QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah QY Qab QFK Qxe QE5 Qai QEr.
Import Q8S Qam FrameIterationWork QbU Qer QaF QlQ Qgi QaI Qap QaA Qao.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qcs Qa5 FrameIterationWork Qer Qa3 QY Qac QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qfd QeR Qzs Qn2.
Import Qai Qap QaA QT Qam QQ Qao Qa3 QnV Qa6 Qac QY Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr QlQ.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import QY Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qaw Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ QY Qai Qcj Qcs QjO QHQ Qet QRx QuZ QLQ QEr QE5 QCO.
Import Qam Qbs QaF QlQ QvS QUR QtQ Qgi QbF QAk Qbb Qa6 QCk.
Import BBPc QCk QvS QlQ.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg4T(op:word 8):YqV(w2n op)=true -> ~(Yxl YcP 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold YqV in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold YdBb in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;lia.
+unfold YdAr in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.
  Lemma Yg4U {F}(s y:state 64 F)j pc(op:word 8):eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) ->~YrS s y j -> ~(YdcC(Ybg(YaX s)pc)op \/95<=w2n op<=127 \/144<=w2n op<=159) -> (w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/YfSJ s \/YfSM s \/YfTE s \/YfT8 true s \/Yg1q s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(YfSJ s))as[A|NA];[right;right;left;exact A|].
destruct(classic(YfSM s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YfTE s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(YfT8 true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Yg1q s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~YfJP s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(YqV(w2n op))eqn:E.
- left;apply(Yg4T op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.
Import QUB QEr Qcj Qcs.
  Definition Yg4V {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=forall head x y j pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->~YrS(dec_clock x)y j ->C(dec_clock x)op ->YGY a ->YGY u.
Definition Yg4W {F}(start:state 64 F)lower:=Yg4V start lower(fun _ op=>w2n op=231 \/w2n op=232) /\Yg4V start lower(fun _ op=>w2n op=86 \/w2n op=87) /\ Yg4V start lower(fun s _=>YfSJ s) /\Yg4V start lower(fun s _=>YfTE s) /\ Yg4V start lower(fun s _=>YfT8 true s) /\Yg4V start lower(fun s _=>Yg1q s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
  Theorem Yg4X input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4W start lower ->Yg4R start lower.
Proof.
intros D start U P(Ext&Jmp&Ari&Byt&Wid&Sho&Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Yg4U(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfT5 a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.
  End Qpy.
Module QbQn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ Qaa Qfd Qak QbD Qaq Qac QeR Qmd QbL QaF Qbm Qaj Ql2 QmR QkO Qa6 QdO QlW QjF Qef Qbb.
Import asm.
Import lemmas.
Import QadR QadT Qdu QadU Q2Y Qbf Qcp Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QRx QwR QadU Qcp QDw Qa3 QtQ Qwf QAk QbF Qmd QkI.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import QT QN Qa2 Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam QdO QZ Qaa Qfd Qak QbD Qaq Qac QeR Qmd QbL QaF Qbm Qaj Ql2 QmR Qef QkO QbI Qcp QfJ QrA QdY QGm QHQ QwR.
  Lemma Yg4Y {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Yjj x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>Yjj x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd8U ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCi f Check))as K.
exact(YbL key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YE z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YE;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yg1 z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya6;tauto|exact Buf]).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd8o x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ydba x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ydbb(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yed x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YEa x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ydbc(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yed x _ ev eq_refl Gx)).
Qed.
  Theorem Yg4Z {F} conditional(s t:state 64 F)ev rec r:mapped s ->YH ev ->Yjj s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->Yjj t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Yjj x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ytn x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yea(jump_body conditional)s P(jump_body conditional)).
{ refine(YdBg(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev&Cur&Empty&St) &Buf).
assert(A:eval x(YfK(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdJ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdBe jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YM8 _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
*split;[unfold YE in*;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word in*;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
*apply(Yjm x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold Ynv in I;lia|exact Buf].
+intros x res y At L E Good;exact(Ys7 q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb2 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Ytn x z ev rec Eq L).
+exact(YpQ(jump_body conditional)s P T YcP(Yg4Y(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
  Theorem Yg4a {F} conditional(s t:state 64 F):mapped s ->eval s Yar=Some(ValWord(n2w(YGu conditional))) ->evaluate(Yz,s)=(None,t) ->YGY s ->YGY t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcA s t ev rec(n2w(YGu conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YGu conditional)));intros z r Run Good.
destruct(Ye1K conditional)as(Route&Look).
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r Route Look eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Yg4Z conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);destruct o as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QbQn.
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
Import Qhz Qlp Qb8 QbK Qaw QdJ QaI Qa5 FrameIterationWork.
Import Qu3 QfP QaR Qbr QLY Qkh QND QkA QRV Qtn Qcp Qcj Qas QqS Qpj Qcs QxX QhF Qhx Qef Qbn QSk QbN QaM QRm Qap QaA Qqh Qf0 Qw5 Qaj Qee Qaz QMb Qzi Qdu Qbm Qbf QcY Q21 QaJ QbD QgM QbOd QU.
Import Qoj Qhg Qnb QaH Qaa QaU QbL QaG SiteTracker QbO QY QNp QwG Qc1.
Import Qxp QUQ QPW Qgk Qag Qcl Qco Qch Qlw QhK Qak Q2N Qzj Qd3 QTU QZ QT Qea Qao Qam Qmx Qai QdD Qob Qdy Qaf QJ Qab Qcf Quq QN QG Qi7 QZU Qjh Q9Q QbMm Q0l Q6C Qb4 Qqz Qdj Qcc Qjd Qjt Qkk Qc9 Q1n Qhk QQ Qah Qac Qaq QuR Qkp Qjz Qng QjS QcP.
Import Base.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A Qod Q94 QZ Qao Qbn QaG QdD Qzj QjS QcX QcK QcP QAl QcQ Qaj.
Import Parameters.
Import extra.
Import QS8 Q5F Qbj Qdy Qc9 QuR Q1p Q3G QZE QRI QRt QcK Qco Qxe QuA QFK QOl Qa6 Qaw.
Import QlV Qdv QZU QoZ QdH QbE7 QbB3 QbB0 QAA Qea Qjh Qyn QfH Qo0 QdX Qav Qi7 QbB2 Qai QcH Qcf Quq QcP Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Q6T Q2N Q0I Qzi Qjt Qaa QjS QaG QQ Qlw Qd3 QbL QcT QaH QaW Qap Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT Qaq QY QaU Qbm Qgk QUQ Qmx Qao Qag Qcl Qam Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qyn Qrl Qj6 Qch Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qmx Qob Qoj Qo6 QoS QjS QlV Qi7 Qjt QRm Qlu Q6T QdY Qhz QoV.
Import Qfx QtW Qcf QjJ QJS QaD Qaz.
Import Qr8 QjO QaB QL2 QL6 QqU QdI QdN QLL QyR QvS QaL Qmf QGm QrA QUx QHQ Q3o Q3v QX0.
Import Q1X QbO QfP QbEO QUB QE5.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qao QaG Qll QaI FrameIterationWork QJ Qab.
Import QmE QaC Qdi Qbs QQ Qag ProtectedGlobal Qco Qae Qad QY.
Import Qds Qhj Qam Qe0 QlD Qmn QmB QdO QZ Qaa Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 QaU Qac Qh9 Qfu QeR Qmd QfX QbL QaF QnH QaA Qap Qbm Qaj Ql2 QmR Qef QkO QEH QKE QpR QCk Qur QyG QzM QaH Qd3 Qcl Qqh Qcp QDK Qcc Qbn Qtn QLv Qcn QbU Qa6 QQZ QDw Qu3 Qhv QtQ QbZ Qwf Qa3 QbF Qf0 Qea QNb QPa Qgi Qkh Qfb Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas QLw QSa Qu5 Q5t QC1 Qj5 QLY Qa5 Qb4 Qkx QuR QWh Qcj QbR Qer QxG Q9a QxS QAi Qg3 QVO QcX QfS Qh7 Qb6 QcH QxY QbEF Qjb Qot QIV QiA QyI Q4Q Qk8 QbK QbEG QbEH QbEI QTQ QbEJ QbEM QLQ QuZ QwR QlQ Q2d QRn QbI Qp3 QaJ QbQC Qnh QuE Q3M QXG QAD Qpm Qtq QbQR Q5S QdE QbQj Qc9 Qai Ql0 QX3 QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qua Qss QC5 Qu3 QcH QfP QAi QlV Qdy Q3G QbQH QbQI Qb4 QbQJ Qtx Qkh Qkx QbQG QfZ Qg1 Qg4 Qmo Qhf Qpc QdL Qb2 Qb6 QbQk Qdv Qm7 Qrt.
Import Q1p Qfx Q0l Q1X QZE QcK Qc9 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdD Qqz Qhk QOl QFK Qx4 Qxe Qw6 Q0o Q93 QNA QEj QNo Qaq QTl Qne Ql0 QXG QuR QE5 Qai Qdj Qco Qaf QuA QRt QRI Qag Qcl QX3 QEr.
Import QaG Qaj Q8S Qnh QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qea Qas Qbd.
Import QmI QCO QdE.
Import Relations.
Import Qrf QSY Qbr QCO Qai QcH QaJ Qcs Qp3 Qa5 FrameIterationWork QU QaG Qaa Qbv Qh7 Qer Qa3 QY Qac Q3M QZ QaR Qb8 QbK QmI Qyb Qx9 QaI.
Import Qtq QIV QC1 Qb4 QfP QC5 QB8 Qu5 QbR.
Import panSem.
Import QQL Qbv Qu5 QB8 QbF Qas Qpj QcP Qef Qtn Qao Qaa QZ Qa3 QaH Qab QNb Qcp.
Import lemmas.
Import QT QN QU Qkj Qub QQ QME QJz QaZ QaY Qlv QtD QdP.
Import asm.
Import QPv QpB QeH QBX Qm3 Qnq QpG Qbq Qp5 Qbu QoO Qmb QbQ Qap QaA Qbe Qa1 Qax QeQ Qam QaH QaM Qa6 QlW QsH.
Import QiN QZ Qaa QjM Qas QhP QjF QaO QfC.
Import alignment.
Import Qr6 Qcl QEN Qjk Qsu Qco QuV Qcw.
Import QP5 QSl Qef QkD Qe8 QaG Qds.
Import QK4 QYf QEH Q9m QW8 QqU QgB Qh7 FrameIterationWork Qcn.
Import Qye QdQ Qfd QcE QfK QeR Qbm QaB Qbc Qql QFR QSd QT8 QA9 Qzs Quz Q9K QrP QTh Qbz Ql8 Q7x QbA6 QR9 QbA4 QVa QSB QC0 QTA QbA5 QCh QBl Qus QdY QWn Qn2 QUV QbAB Qi0 Q7o.
Import QKU QrA Qai Qap QaA QT QN Qqy QgT Qam QaY QU QQ QZ QiN Qc2 Qao Qa3 QzO QEY QnV QkN QaM QaH Qa6 QaZ QaO Qpa Qsp QmO Qa1 Qaz QeQ QBY Qld QsO Qcz QcY QE9 Ql5 Qbn Qa4 Qba Qax QeC QcW Qfv Qlm Qak Quc Qvz QFZ QGl Qaf Qac QY Qas Qbv Qcq Qib Qah Qaa QgE Qjm QbL Qox QG QbK QJ QFy QqG QuB QHW QGT QFI Qae Qcc.
Import Qa2 Qc1 QpT Qk6 Qcp Qbi Qbj QzY QFS QGL QdI Qi5 Qb1 Qjq QGK Qag ProtectedGlobal Qau Qa7 Qgg QcI.
Import QJL QdN QEA QKF Qhg QLb Qee QnD QK0 Qmf QzT Qab Qaj QK1 QjG QfE QEO Qqr QlC QaN Qbp Qkm QIs Qcd Qp0 QHk Qaq QbD QCE QF0 QLk QIk QQH QiP Q4W.
Import QR3 QC1 QbI QcM QXG Qbr QlQ Qkx QIV Qhv.
Import finite_map alist.
Import QN QT QJ Qaf QU Qyt QaO QbH QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK QQ QGv QRH QbL Qcw Qr6 Qc1 Qbz Qco QuV QFl QgZ Qj5 QUU Qjk QEN.
Import QdJ Qbo QY Qa5 FrameIterationWork QtV.
Import QnE Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas Q2f Qpq QmT QjR QuM Qsl Qjf QbX QHc QAN Q4c QtU Qs7 Qe7 Qe9 Qs3 Qje QjX Q5m QTI QT6 QpM Qgl Q51 Qkw Q5J Q6o QSX QVC Qak QbQ QZd Q7g QW6 Qoa.
Import Qa5 FrameIterationWork Qvv QyQ QZ Qbe QaR QfC.
Import QAX Qh7 Qa3 QfQ Qhh Qyb QRz QbR Qb5 Qpt QtH Qmz QFH QnE Q6x Qb4 Qgi QX3 Qnc.
Import Qaq Qaf Qcg QlT Qvn QaEv Qk5 Qdj QvB ProtectedGlobal Qqq QcP Qmw QAP Qlu Qav.
Import Qbz QY QaJ QYq Qke QiY QdX Q8h Qad Qax QN QU Qes QpC Qa1 QjM Qbw Qdd Qbq QQ QT Qfz QaB Qnt Qgt Qlx QoH QjU QJ Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qap Qbu Qi2 Qaz QeC Qep QhO QoK.
Import alist.
Import panProps.
Import Ql4 Qqj QoY Qgn QcZ Qo1 Qsv Qsr QfW Qlx QdB Qc8 QmY Qaj Qi8.
Import Qf1 Qrs Qrk QpA Qpw QsK QsU Qt6 QsZ Qs4 Qsh Qs1 Qk7 QtK.
Import QrC ProtectedGlobal QnC QfY Qa2.
Import Qs0 Qrg QkS Qoz Qqw QsE QqX QaN Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd Qbo Qan QlJ Qcm Qlq QoP QcS Qah Qaw QbH QmK QmV Qke Qaq Qci Qcg QgF Qvn QlT QsY QBE Qsu QkP Qbw QvB Qag Qvw Qy8 QAP Qmw QaJ QfT Qa5 QBf QAr QbG QBF QCt QCR QjF QbJ Qep Qwa QrT QaO Qc1 QlR QlW QxK QeQ Qkl QBS Qfu Qwn.
Import MessageFields QjM.
Import QQ9 QmX QGW Qys.
Import QYR Qaf Qav QbN QIH QaV QJd QG QdT Qb2 Qbg QPM Qdj QaI QXw Qc7 QwB QT Qax QU Qaa Qaz Qao QaB QN QQ QdA QaH QaM Qap QaA Qhc Qa1 QaK QZ Qos Qe0 Qy2 Qy5 QuP Qc2 QgP Qbd Qej Qlg QbY QoB QaeJ Q1u QiY QpO QcE QcX Qab QbU Qrh QaZ.
Import FrameIterationWork QnE.
Import QJ QY QbB Qbc Qyy Qai QaW Qas Qnc Q5P Qcj Qcs QjO QHQ Qkx QU6 QUS QOr QLH QyS Qlk QWk QRn QbI QkT QGg QFO QSY Qet Qbv Qcq QRx QvN QlN Qus QM4 QbQl QuZ QLQ QEr QXG QE5 QCO QX3.
Import QbQm Qr8 Qk8 Qcp Q9M Q9N Qad Qae QfK QQC QwR Q9Y QUx Qam QYL Qt8 Qb4O Qb4P QgD QaQ Qb9 QeK Qxw Qbs QrL QaF QlQ QEy QvS QbD7 QUR Qd5 QtQ Qhv Qgi QfI Qru QbF QAk Qfb QbZ QlS QpR QMI QMP QMj QOY Quk Qd6 Qbb QOz Qa6 Qn3 QaY Qfr Q0A Q2y Q2L Qad5 QTJ QCk.
Import BBPc QCI QCk QvS QlQ.
Import QUB QEr Qcj Qcs.
Import Qpy QbQn QwR.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4b {F}(start:state 64 F)lower:=Yg4V start lower(fun _ op=>w2n op=231 \/w2n op=232) /\ Yg4V start lower(fun s _=>YfSJ s) /\Yg4V start lower(fun s _=>YfTE s) /\ Yg4V start lower(fun s _=>YfT8 true s) /\Yg4V start lower(fun s _=>Yg1q s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4b start lower ->Yg4W start lower.
Proof.
intros D start U P(Ext&Ari&Byt&Wid&Sho&Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Yg4a false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg4a true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBJump.
Module QbQo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qfd QfK QeR QaF Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QRx QEy QwR QlN Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN Qajn QHQ QGm QrA Qcp Qab Qaj QQ QT QN Qao QZ Qbm Qfd QfK QeR QJ QarC Qa3D Qbd QaF QbJ.
Import extra.
Import QQ Qaj Qcp.
Import Qajn QrA QGm QHQ QbAk QEy QwR QarC.
  Lemma Yg4c {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjj s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->Yjj t ev rec.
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
apply(YO3 u(set_locals(locals s)u)ev rec eq_refl).
exact(YdcG en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YO3 s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
  Theorem Yg4d {F} exchange(s t:state 64 F):mapped s ->eval s Yar=Some(ValWord(n2w(YMk exchange))) ->evaluate(Yz,s)=(None,t) ->YGY s ->YGY t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdcA s t ev rec(n2w(YMk exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=YaY s(n2w(YMk exchange)));intros z r Run Good.
destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r Route Look eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjj x ev rec ->evaluate(Ye0I a b,x)=(r0,u) ->YaZ r0 ->Yjj u ev rec)by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(Yg4c x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yel(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->Yjj x ev rec ->evaluate(stmt,x)=(r0,u) ->YaZ r0 ->Yjj u ev rec)by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Ys7 stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,Yjj x ev rec ->Ya6 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yx u=Yx x ->memaddrs u=memaddrs x ->Yjj x ev rec ->Yjj u ev rec)by(intros x u E _;exact(Ytn x u ev rec E)).
assert(Le:Yjj(set_locals FEMPTY(dec_clock en))ev rec)by exact(YO3 s _ ev rec eq_refl L).
destruct exchange.
- exact(Yf8s ev rec(fun x=>Yjj x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(Yf8r ev rec(fun x=>Yjj x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QbQo.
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
Import Qhz Qlp Qb8 QbK Qaw QdJ QaI Qa5 FrameIterationWork.
Import Qu3 QfP QaR Qbr QLY Qkh QND QkA QRV Qtn Qcp Qcj Qas QqS Qpj Qcs QxX QhF Qhx Qef Qbn QSk QbN QaM QRm Qap QaA Qqh Qf0 Qw5 Qaj Qee Qaz QMb Qzi Qdu Qbm Qbf QcY Q21 QaJ QbD QgM QbOd QU.
Import Qoj Qhg Qnb QaH Qaa QaU QbL QaG SiteTracker QbO QY QNp QwG Qc1.
Import Qxp QUQ QPW Qgk Qag Qcl Qco Qch Qlw QhK Qak Q2N Qzj Qd3 QTU QZ QT Qea Qao Qam Qmx Qai QdD Qob Qdy Qaf QJ Qab Qcf Quq QN QG Qi7 QZU Qjh Q9Q QbMm Q0l Q6C Qb4 Qqz Qdj Qcc Qjd Qjt Qkk Qc9 Q1n Qhk QQ Qah Qac Qaq QuR Qkp Qjz Qng QjS QcP.
Import Base.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A Qod Q94 QZ Qao Qbn QaG QdD Qzj QjS QcX QcK QcP QAl QcQ Qaj.
Import Parameters.
Import extra.
Import QS8 Q5F Qbj Qdy Qc9 QuR Q1p Q3G QZE QRI QRt QcK Qco Qxe QuA QFK QOl Qa6 Qaw.
Import QlV Qdv QZU QoZ QdH QbE7 QbB3 QbB0 QAA Qea Qjh Qyn QfH Qo0 QdX Qav Qi7 QbB2 Qai QcH Qcf Quq QcP Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Q6T Q2N Q0I Qzi Qjt Qaa QjS QaG QQ Qlw Qd3 QbL QcT QaH QaW Qap Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT Qaq QY QaU Qbm Qgk QUQ Qmx Qao Qag Qcl Qam Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qyn Qrl Qj6 Qch Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qmx Qob Qoj Qo6 QoS QjS QlV Qi7 Qjt QRm Qlu Q6T QdY Qhz QoV.
Import Qfx QtW Qcf QjJ QJS QaD Qaz.
Import Qr8 QjO QaB QL2 QL6 QqU QdI QdN QLL QyR QvS QaL Qmf QGm QrA QUx QHQ Q3o Q3v QX0.
Import Q1X QbO QfP QbEO QUB QE5.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qao QaG Qll QaI FrameIterationWork QJ Qab.
Import QmE QaC Qdi Qbs QQ Qag ProtectedGlobal Qco Qae Qad QY.
Import Qds Qhj Qam Qe0 QlD Qmn QmB QdO QZ Qaa Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 QaU Qac Qh9 Qfu QeR Qmd QfX QbL QaF QnH QaA Qap Qbm Qaj Ql2 QmR Qef QkO QEH QKE QpR QCk Qur QyG QzM QaH Qd3 Qcl Qqh Qcp QDK Qcc Qbn Qtn QLv Qcn QbU Qa6 QQZ QDw Qu3 Qhv QtQ QbZ Qwf Qa3 QbF Qf0 Qea QNb QPa Qgi Qkh Qfb Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas QLw QSa Qu5 Q5t QC1 Qj5 QLY Qa5 Qb4 Qkx QuR QWh Qcj QbR Qer QxG Q9a QxS QAi Qg3 QVO QcX QfS Qh7 Qb6 QcH QxY QbEF Qjb Qot QIV QiA QyI Q4Q Qk8 QbK QbEG QbEH QbEI QTQ QbEJ QbEM QLQ QuZ QwR QlQ Q2d QRn QbI Qp3 QaJ QbQC Qnh QuE Q3M QXG QAD Qpm Qtq QbQR Q5S QdE QbQj Qc9 Qai Ql0 QX3 QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qua Qss QC5 Qu3 QcH QfP QAi QlV Qdy Q3G QbQH QbQI Qb4 QbQJ Qtx Qkh Qkx QbQG QfZ Qg1 Qg4 Qmo Qhf Qpc QdL Qb2 Qb6 QbQk Qdv Qm7 Qrt.
Import Q1p Qfx Q0l Q1X QZE QcK Qc9 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdD Qqz Qhk QOl QFK Qx4 Qxe Qw6 Q0o Q93 QNA QEj QNo Qaq QTl Qne Ql0 QXG QuR QE5 Qai Qdj Qco Qaf QuA QRt QRI Qag Qcl QX3 QEr.
Import QaG Qaj Q8S Qnh QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qea Qas Qbd.
Import QmI QCO QdE.
Import Relations.
Import Qrf QSY Qbr QCO Qai QcH QaJ Qcs Qp3 Qa5 FrameIterationWork QU QaG Qaa Qbv Qh7 Qer Qa3 QY Qac Q3M QZ QaR Qb8 QbK QmI Qyb Qx9 QaI.
Import Qtq QIV QC1 Qb4 QfP QC5 QB8 Qu5 QbR.
Import panSem.
Import QQL Qbv Qu5 QB8 QbF Qas Qpj QcP Qef Qtn Qao Qaa QZ Qa3 QaH Qab QNb Qcp.
Import lemmas.
Import QT QN QU Qkj Qub QQ QME QJz QaZ QaY Qlv QtD QdP.
Import asm.
Import QPv QpB QeH QBX Qm3 Qnq QpG Qbq Qp5 Qbu QoO Qmb QbQ Qap QaA Qbe Qa1 Qax QeQ Qam QaH QaM Qa6 QlW QsH.
Import QiN QZ Qaa QjM Qas QhP QjF QaO QfC.
Import alignment.
Import Qr6 Qcl QEN Qjk Qsu Qco QuV Qcw.
Import QP5 QSl Qef QkD Qe8 QaG Qds.
Import QK4 QYf QEH Q9m QW8 QqU QgB Qh7 FrameIterationWork Qcn.
Import Qye QdQ Qfd QcE QfK QeR Qbm QaB Qbc Qql QFR QSd QT8 QA9 Qzs Quz Q9K QrP QTh Qbz Ql8 Q7x QbA6 QR9 QbA4 QVa QSB QC0 QTA QbA5 QCh QBl Qus QdY QWn Qn2 QUV QbAB Qi0 Q7o.
Import QKU QrA Qai Qap QaA QT QN Qqy QgT Qam QaY QU QQ QZ QiN Qc2 Qao Qa3 QzO QEY QnV QkN QaM QaH Qa6 QaZ QaO Qpa Qsp QmO Qa1 Qaz QeQ QBY Qld QsO Qcz QcY QE9 Ql5 Qbn Qa4 Qba Qax QeC QcW Qfv Qlm Qak Quc Qvz QFZ QGl Qaf Qac QY Qas Qbv Qcq Qib Qah Qaa QgE Qjm QbL Qox QG QbK QJ QFy QqG QuB QHW QGT QFI Qae Qcc.
Import Qa2 Qc1 QpT Qk6 Qcp Qbi Qbj QzY QFS QGL QdI Qi5 Qb1 Qjq QGK Qag ProtectedGlobal Qau Qa7 Qgg QcI.
Import QJL QdN QEA QKF Qhg QLb Qee QnD QK0 Qmf QzT Qab Qaj QK1 QjG QfE QEO Qqr QlC QaN Qbp Qkm QIs Qcd Qp0 QHk Qaq QbD QCE QF0 QLk QIk QQH QiP Q4W.
Import QR3 QC1 QbI QcM QXG Qbr QlQ Qkx QIV Qhv.
Import finite_map alist.
Import QN QT QJ Qaf QU Qyt QaO QbH QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK QQ QGv QRH QbL Qcw Qr6 Qc1 Qbz Qco QuV QFl QgZ Qj5 QUU Qjk QEN.
Import QdJ Qbo QY Qa5 FrameIterationWork QtV.
Import QnE Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas Q2f Qpq QmT QjR QuM Qsl Qjf QbX QHc QAN Q4c QtU Qs7 Qe7 Qe9 Qs3 Qje QjX Q5m QTI QT6 QpM Qgl Q51 Qkw Q5J Q6o QSX QVC Qak QbQ QZd Q7g QW6 Qoa.
Import Qa5 FrameIterationWork Qvv QyQ QZ Qbe QaR QfC.
Import QAX Qh7 Qa3 QfQ Qhh Qyb QRz QbR Qb5 Qpt QtH Qmz QFH QnE Q6x Qb4 Qgi QX3 Qnc.
Import Qaq Qaf Qcg QlT Qvn QaEv Qk5 Qdj QvB ProtectedGlobal Qqq QcP Qmw QAP Qlu Qav.
Import Qbz QY QaJ QYq Qke QiY QdX Q8h Qad Qax QN QU Qes QpC Qa1 QjM Qbw Qdd Qbq QQ QT Qfz QaB Qnt Qgt Qlx QoH QjU QJ Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qap Qbu Qi2 Qaz QeC Qep QhO QoK.
Import alist.
Import panProps.
Import Ql4 Qqj QoY Qgn QcZ Qo1 Qsv Qsr QfW Qlx QdB Qc8 QmY Qaj Qi8.
Import Qf1 Qrs Qrk QpA Qpw QsK QsU Qt6 QsZ Qs4 Qsh Qs1 Qk7 QtK.
Import QrC ProtectedGlobal QnC QfY Qa2.
Import Qs0 Qrg QkS Qoz Qqw QsE QqX QaN Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd Qbo Qan QlJ Qcm Qlq QoP QcS Qah Qaw QbH QmK QmV Qke Qaq Qci Qcg QgF Qvn QlT QsY QBE Qsu QkP Qbw QvB Qag Qvw Qy8 QAP Qmw QaJ QfT Qa5 QBf QAr QbG QBF QCt QCR QjF QbJ Qep Qwa QrT QaO Qc1 QlR QlW QxK QeQ Qkl QBS Qfu Qwn.
Import MessageFields QjM.
Import QQ9 QmX QGW Qys.
Import QYR Qaf Qav QbN QIH QaV QJd QG QdT Qb2 Qbg QPM Qdj QaI QXw Qc7 QwB QT Qax QU Qaa Qaz Qao QaB QN QQ QdA QaH QaM Qap QaA Qhc Qa1 QaK QZ Qos Qe0 Qy2 Qy5 QuP Qc2 QgP Qbd Qej Qlg QbY QoB QaeJ Q1u QiY QpO QcE QcX Qab QbU Qrh QaZ.
Import FrameIterationWork QnE.
Import QJ QY QbB Qbc Qyy Qai QaW Qas Qnc Q5P Qcj Qcs QjO QHQ Qkx QU6 QUS QOr QLH QyS Qlk QWk QRn QbI QkT QGg QFO QSY Qet Qbv Qcq QRx QvN QlN Qus QM4 QbQl QuZ QLQ QEr QXG QE5 QCO QX3.
Import QbQm Qr8 Qk8 Qcp Q9M Q9N Qad Qae QfK QQC QwR Q9Y QUx Qam QYL Qt8 Qb4O Qb4P QgD QaQ Qb9 QeK Qxw Qbs QrL QaF QlQ QEy QvS QbD7 QUR Qd5 QtQ Qhv Qgi QfI Qru QbF QAk Qfb QbZ QlS QpR QMI QMP QMj QOY Quk Qd6 Qbb QOz Qa6 Qn3 QaY Qfr Q0A Q2y Q2L Qad5 QTJ QCk.
Import BBPc QCI QCk QvS QlQ.
Import QUB QEr Qcj Qcs.
Import Qpy QbQn QwR.
Import BBJump QbQo QEy.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4e {F}(start:state 64 F)lower:=Yg4V start lower(fun s _=>YfSJ s) /\Yg4V start lower(fun s _=>YfTE s) /\ Yg4V start lower(fun s _=>YfT8 true s) /\Yg4V start lower(fun s _=>Yg1q s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4e start lower ->Yg4b start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(Yg4d false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg4d true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
  End BBSwap.
Module QbQp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QaG Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK QbD QaU Qac QeR QbL QaF Qaj Qcp Qa6 QDw QtQ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qa5.
Import SourceSemantics.
Import QRx QwR QLH QgM Qt8 QCi QOr QbDJ Qa6 Qcp QyL Qah QbCy Qa3.
Import FrameIterationWork Qfr.
Import Qwf QtQ Qgi QPa Qdu Qfd QfK.
Import QOi SiteTracker Qaj.
Import QbD QlW QjF Qbb.
Import asm.
Import lemmas.
Import QadT Qdu Qcp Qwf QtQ Qgi QbD4 Qah QwR QOr QLH Qa3 QUS QLQ.
Import QbQn QrA QdY QGm QHQ QbCy.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg4f {F}(s t:state 64 F)ev rec:YH ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Yjj s ev rec ->Yjj t ev rec.
Proof.
intros Fr G Keep((V&Cur&Empty&Stack) &Buf).
pose proof(YGN s t ev Fr Keep)as Fields.
split.
- unfold Ya6,YE,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(Yjm s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold Ynv in I;lia|exact Buf].
Qed.
Lemma Yg4g {F} root(start:state 64 F)ev rec fuel p:mapped start ->YH ev ->Yel(effect_function YcP fuel)p=true ->Yea root start(fun x=>Yjj x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Ys7 p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.
Lemma Yg4h input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yea QG.entry_call start(fun x=>Yjj x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>Yjj x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbMf;[exact(fun s t=>Ytn s t ev rec)| |].
- apply(Yg4Y _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMc.
+apply(Yg4g _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfL9 input ctxt s0 k P D(fun x y=>Ytn x y ev rec)_ _).
*intros x y(G&H);exact(Yg4f x y ev rec Fr G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yg4Y _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.
Lemma Yg4i input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->Yea QG.entry_call start(fun x=>Yjj x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>Yjj x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbMf;[exact(fun s t=>Ytn s t ev rec)| |].
- apply(Yg4Y _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMc.
+apply(Yg4g _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfKB input ctxt s0 k P D(fun x y=>Ytn x y ev rec) (fun x y G H=>Yg4f x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Ys7 YdBm u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good||contradiction.
Qed.
Theorem Yg4j input ctxt s0 k s t ev rec(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yea QG.entry_call start(fun x=>Yjj x ev rec)body ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjj s ev rec ->evaluate(Yz,s)=(None,t) ->Yjj t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(YdcA s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YGI _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKL en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YO3 s _ ev rec eq_refl Live)Body);destruct o;exact Flow||contradiction.
Qed.
Theorem Yg4k input ctxt s0 k s z ev rec op r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start dispatcher s ->Y1X op=true ->Ya s(strlit "op")op ->YH ev ->Yjj s ev rec ->evaluate(dispatcher,s)=(r,z) ->Yah r ->Yjj z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Yjj x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ytn x y ev rec Eq)).
refine(Yd8S dispatcher s P T YfK4 _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Yg4Y dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(YfK3 input ctxt s0 k dispatcher s P D At(fun x y G H=>Yg4f x y ev rec Fr G H)site f args Ws Here).
Qed.
  Theorem Yg4l input ctxt s0 k s t(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(w2w b)) ->In(w2n b)YfSI ->mapped s ->evaluate(Yz,s)=(None,t) ->YGY s ->YGY t.
Proof.
intros D start Root Fetch Member M Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct tload_nullary_route as(R&Fn).
exact(Yg4j input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg4h input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yar=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct calldata_nullary_route as(R&Fn).
exact(Yg4j input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg4i input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:Y1X(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(YdcA s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(Yg4k input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YO3 s _ ev rec eq_refl L)Run Good).
Qed.
End QbQp.
Module QpH.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qap QaA Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qac Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QJ QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO QE5.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qac QaA Qap Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qj5 Qa5 Qer QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qah Qab QFK Qxe QE5 Qai.
Import Q8S FrameIterationWork Qer Qgi QaI Qap QaA Qao.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qa5 FrameIterationWork Qer Qa3 Qac QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs Qn2.
Import Qai Qap QaA QT QQ Qao Qa3 QnV Qa6 Qac Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qai Qet QRx QE5 QCO.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import Qpy.
Import BBJump.
Import BBSwap QbQp.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4m {F}(start:state 64 F)lower:=Yg4V start lower(fun s _=>YfTE s) /\ Yg4V start lower(fun s _=>YfT8 true s) /\Yg4V start lower(fun s _=>Yg1q s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4m start lower ->Yg4e start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg4l input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.
  End QpH.
Module QbQq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak Qaq QaU QbL QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qdu Qau QRJ Qa3 Qb4Q QlN QgP.
Import Qgi QtQ FrameIterationWork Qbr.
Import Q8S Qb4Y QgD QbQn QrA QdY QGm QHQ.
  Lemma Yg4n {F}(s:state 64 F)ev rec site f args cost p ls rt r z:YsD f=Some cost ->mapped s ->YH ev ->YN site f args ->Yjj s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->Yjj z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs&Args&Look&_).
unfold YsD in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Yg4Y site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as((Ev&_) &_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yo by lia;lia).
destruct L as((V&Cur&Empty&St) &Buf);split.
+unfold Ya6,YE,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+apply(Yjm s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold Ynv in I;lia|exact Buf].
Qed.
  Theorem Yg4o {F}(s t:state 64 F)(b:word 8):mapped s ->Ysj s b ->eval s Yar=Some(ValWord(w2w b)) ->evaluate(Yz,s)=(None,t) ->YGY s ->YGY t.
Proof.
intros M(ev' &Act&Short)Fetch Run(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V&_) &_);unfold YE in Act,V;rewrite V in Act;injection Act as<-.
apply(YdcA s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,YsD f=Some cost ->mapped x ->YH ev ->YN site f args ->forall p ls rt r0 y,Yjj x ev rec ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yah r0 ->Yjj y ev rec)by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(Yg4n x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(YeqP ev rec(fun x=>Yjj x ev rec)(fun x H=>proj1 H)(fun x y E=>Ytn x y ev rec E)Calls(YaY s(w2w b))z(w2w b)r Short eq_refl M Fr(YO3 s _ ev rec eq_refl L)Step Flow).
Qed.
End QbQq.
Module QpJ.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qap QaA Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qac Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QJ QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO QE5.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qac QaA Qap Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qj5 Qa5 Qer QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qah Qab QFK Qxe QE5 Qai.
Import Q8S QgD FrameIterationWork Qer Qgi QaI Qap QaA Qao.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qa5 FrameIterationWork Qer Qa3 Qac QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs Qn2.
Import Qai Qap QaA QT QQ Qao Qa3 QnV Qa6 Qac Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qai Qet QRx QE5 QCO.
Import QgD Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import Qpy.
Import BBJump.
Import BBSwap.
Import QpH QbQq QCO QgD.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4p {F}(start:state 64 F)lower:=Yg4V start lower(fun s _=>YfTE s) /\Yg4V start lower(fun s _=>YfT8 true s) /\ (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y).
Theorem Yg4q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4p start lower ->Yg4m start lower.
Proof.
intros D start U P(Byt&Wid&Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Ysj a b)by(exists ev';exact(conj Act Cell)).
exact(Yg4o a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.
  End QpJ.
Module QbQr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDw QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qas Qa5.
Import SourceSemantics.
Import QbI QkT QSY Qet Qbv Qcq.
Import QE5 QGg QHQ.
  Theorem Yg4r {F} wide(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(Y7W wide))) ->mapped s ->Y7 s ->YaB s ev rec ->Yad s ev/\YL5(memory s)ev=true ->evaluate(Yz,s)=(None,t) ->YGY s ->YGY t.
Proof.
intros Fetch M Arena L(Buf&Check)Call(ev' &rec' &Fr&Gap& (St' &_)).
pose proof L as((V&Cur&_) &_);destruct St' as(V' &Cur' &_).
unfold YE in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
apply andb_true_iff in Check as(Al&Low).
assert(Aligned:YdH s ev)by(exists(Y8(memory s)ev 32);split;[apply Ybs|now apply N.eqb_eq]).
assert(Safe:YfLm wide s(Y8(memory s)ev 32)(Y8(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(YfTB wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfMI wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt&_) &Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QbQr.
Module QpK.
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
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qcj Qcs Qap QaA Qdu.
Import Qoj SiteTracker QbO QY QwG.
Import Qxp QUQ QPW QhK QT Qao Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qac Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QJ QY QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QY QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO QE5.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qac QaA Qap Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qcs Qbr QG Qaw QaR Qah Qj5 Qa5 Qcj Qer QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah QY Qab QFK Qxe QE5 Qai.
Import Q8S FrameIterationWork Qer Qgi QbZ QaI Qap QaA Qao.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qcs Qa5 FrameIterationWork Qer Qa3 QY Qac QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs Qn2.
Import Qai Qap QaA QT QQ Qao Qa3 QnV Qa6 Qac QY Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import QY Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qaw Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qcj Qcs Qet QRx QE5 QCO.
Import Qbs QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc.
Import Qcj Qcs.
Import Qpy.
Import BBJump.
Import BBSwap.
Import QCO.
Import QpJ QbQr QE5.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4s {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YrS(dec_clock x)y j ->YbX start y.
Lemma Yg4t input ctxt s0 k lower wide:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4V start lower(fun s _=>YfT8 wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' &Pc' &Fs) &Fields);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev&rec&tail&root&stack&L&_).
exact(Yg4r wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(Yey x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.
Theorem Yg4u input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4s start lower ->Yg4p start lower.
Proof.
intros D start U P Short;split;[exact(Yg4t input ctxt s0 k lower false D U P)|split;[exact(Yg4t input ctxt s0 k lower true D U P)|exact Short]].
Qed.
  End QpK.
Module Qpf.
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
Import Qb8 Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qcj Qas Qcs Qap QaA Qdu.
Import Qoj SiteTracker QbO QY QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qai Qob Qaf QJ Qab QG Qjd Qjt QQ Qah Qac Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai Qaf Qaq QJ QY QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ Qaf QT Qaq QY QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QjO.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qam Qaq Qac QaF QaA Qap Qcn QbU Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas Qj5 Qa5 Qcj Qer Qk8 QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah QY Qab QFK Qxe Qaq Qai Qaf.
Import Q8S Qam FrameIterationWork QbU Qer QaF Qcn Qgi QaI Qap QaA Qao Qas.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qcs Qa5 FrameIterationWork Qer Qa3 QY Qac QaR Qb8 QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs Qn2.
Import Qai Qap QaA QT Qam QQ Qao Qa3 QnV Qa6 Qaf Qac QY Qas Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs Qaq QCE.
Import QcM Qbr.
Import finite_map alist.
Import QT QJ Qaf QO2 QG QPC Qof Qaq Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import Qaq Qaf ProtectedGlobal.
Import QY Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qaw Qke Qaq QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qaf QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ QY Qai Qas Q5P Qcj Qcs QjO Qet QRx QCO.
Import Qk8 Qam Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import Qcj Qcs.
Import BBJump.
Import BBSwap.
Import QCO.
Import QpK BBPc.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yg4v {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->YbE(dec_clock x)y j ->YbX start y.
Definition Yg4w {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Definition Yg4x {F}(start:state 64 F)lower:=Yg4v start lower/\Yg4w start lower.
Theorem Yg4y input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg4x start lower ->Yg4s start lower.
Proof.
intros D start U P(Clean&Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbE(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(Yg4P _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
destruct(YTW(Ybg(YaX(dec_clock x))pc)u Body)as(op&Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qpf.
Module QbQs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QdO Qaa Qfd Qak QbD Qaq Qac QeR QaF Qbm Qaj Qbb Qa6.
Import SourceSemantics.
Import QaZ Qfd.
Import QDw Qj5 QbF QPa Qkh Qbr QG QaR Qa5 QRx QvN QgM Qt8 QCi QbD QOr.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import QHV QOi Qdu QkI QfJ Qwf QwR QFO QBu QN QT QU Qaa Qao QQ QbI Qas Qa6 QlQ Qgi Qhv QtQ QbZ QdY Qbb Qa3 Qarf QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QqN.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QG QT QN Qfx QaI QJ QY Qa5 QaR Qab Qak QU.
Import QaF Qfd Qao Qaa Qac FrameIterationWork Qaj Qbd QeR.
Import Qbr QaX Qcw Qeg.
Import QZ6 QQ QbCW QbCa QiP QbI QbCZ Qas QqN QbD Qaq Q8R QBu QbCR QdY.
Import QbCg QGm QrA ProtectedGlobal.
Import QgA QbCc QbCh Qom QzK Q1j QFO Qir.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg4z {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcQ(output_body rev)e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfMm x z ev ->P x ->P z) ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->P y/\Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDC e x z ev rec D Bx))).
assert(ObsOut:forall a,YOo ev rec a ->forall i,List.In i YSv ->Ymu(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ymu;cbn in I.
- left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfMm x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfMr x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfMs x z ev Fr K Bf)|exact(YfMt x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((YBq(output_body rev)e Q T _(YpQ _ _ Q T YfMx _ M 5)M YfIO _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfMx in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfMy x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfMy x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfIR _ Mark)as(i&Off& ->).
destruct(YfIa e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YSv)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Import QGm QrA QdY QFO.
  Lemma Yg50 {F}(start e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(Yg4z start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.
  Theorem Yg51 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w(YMA rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YfN9 input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=YaY s(n2w(YMA rev))).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcA s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YGI _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfIS rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKL en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg50 start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQs.
Module Qoy.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qas Qap QaA Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qam Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qac Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai QJ QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QQ Qap Qdu QG QJ QT QUQ Qao Qam Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QjO.
Import QbO.
Import QT QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qam Qac QaF QaA Qap Qcn QbU Qa6 QDw QtQ QbZ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qah Qas Qj5 Qa5 Qer QlQ QbI QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qah Qab QFK Qxe Qai.
Import Q8S Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qas.
Import QCO.
Import Relations.
Import Qbr QCO Qai Qa5 FrameIterationWork Qer Qa3 Qac QaR QaI.
Import panSem.
Import QbF Qas Qao Qa3 Qab.
Import lemmas.
Import QT QQ QdP.
Import asm.
Import Qp5 Qap QaA Qam Qa6 QlW.
Import Qas QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork Qcn.
Import Qzs Qn2.
Import Qai Qap QaA QT Qam QQ Qao Qa3 QnV Qa6 Qac Qas Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QbI QcM Qbr QlQ.
Import finite_map alist.
Import QT QJ QO2 QG QPC Qof Qsu QbJ Qao QBm QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QQ QT QJ Qap.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qah Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT Qao QQ Qap QaA QuP QbY QiY Qab QbU.
Import FrameIterationWork.
Import QJ Qai Qas QjO QbI Qet QRx QbQl QCO.
Import QbQm Qam Qbs QaF QlQ QUR QtQ Qgi QbF QAk QbZ Qbb Qa6.
Import BBPc QlQ.
Import BBJump.
Import BBSwap.
Import QCO.
Import BBPc.
Import Qpf QbQs QgA.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma Yg52 {F}(start x y u:state 64 F)pc:YbX start x ->evaluate(YR,dec_clock x)=(None,y) ->y=Ykr(dec_clock x)u pc -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') -> (forall ev rec,YaB(Ybg(YaX(dec_clock x))pc)ev rec ->Yad(Ybg(YaX(dec_clock x))pc)ev ->YH ev ->w2n rec+104<=w2n ev ->YdL(Ybg(YaX(dec_clock x))pc)u ev rec/\Yad u ev) ->YbX start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0&rec0&tail&root&stack&L0&_&_&_&_&Buf0&_).
pose proof L0 as((V0&Cur0&_) &_& (e&c&E&C&Fe&Low&G&_)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk&Bu).
apply(Yg4M start(dec_clock x)y(Yg4L start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V&Cu&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu&_) &_) &_).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.
  Definition Yg53 {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Definition Yg54 {F}(start:state 64 F)lower:=Yg4v start lower/\Yg53 start lower.
Theorem Yg55 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg54 start lower ->Yg4x start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YMA rev ->YbX start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(Yg52 start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(Yg51 input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.
  End Qoy.
Module QbQt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QZ Qaa Qfd Qak QbD Qaq QaU Qac QeR QaF Qbm Qaj Qbb Qa6.
Import SourceSemantics.
Import QaZ Qfd.
Import QDw Qj5 QbF QPa Qkh Qbr QG QaR Qa5 QRx QvN QgM Qt8 QCi QbD QOr.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import QHV QOi Qdu QkI QfJ Qwf QwR QFO QBu QN QT QU Qaa QZ Qao QQ QbI Qbv Qas Qa6 QlQ Qgi QtQ QbZ QdY Qbb Qa3 Qarf QJ Qac.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QqN.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx QaI Qa5 QaR.
Import QaF Qfd FrameIterationWork Qbd QeR.
Import Qbr Qcw Qeg.
Import QZ6 QbCW QbCa QiP QbCZ QgA QqN QaU QbD Q8R QbCR Qao QbI QgM QbCg QBu QGm QrA QdY QoA QbCm QiQ QaZ Qt8 QHV QCi Qarf Qbv Qet.
Import QeN SiteTracker.
Import QmS QqB QbDQ QTB QzK Q1j QFO Qom QAk QbF.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qaq QaT QG QZ QU Qaa Qac Qak Qaj QgU Qas QbX Qab Qau Qfq Qa7 Qbb Qir.
Import list.
Import alist.
Import QbDU QV5 QmF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg56 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjs mark(effect_function YXW 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcQ body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Yjw e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yad x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(body,e)=(o,y) ->YaZ o ->P y/\Yjw e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDC e x z ev rec D Bx))).
refine((YBq body e Q T _(YpQ _ _ Q T YXW _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YXW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Import QGm QrA QdY QFO.
Lemma Yg57 {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOx e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaB e ev rec ->Yad e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YOx,e)=(o,y) ->YaZ o ->Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yg56 start e y YOx YfNC ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YfNO e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.
  Theorem Yg58 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfNW input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 62)).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcA s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YGI _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YOx FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKL en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YOx(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg57 start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
  Lemma Yg59 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjs mark(effect_function(YfNb w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcQ body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->Yjw e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YN site w args ->Yjw e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdS x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yad x ev ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(body,e)=(o,y) ->YaZ o ->P y/\Yjw e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDC e x z ev rec D Bx))).
refine((YBq body e Q T _(YpQ _ _ Q T(YfNb w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNb,YXW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkR body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma Yg5A {F}(start e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH3 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->YaB e ev rec ->evaluate(YH3,e)=(o,y) ->YaZ o ->Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yg59 start e y YH3(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfNa e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.
  Theorem Yg5B input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfNo input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcA s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YfNk s t data _ z r M Fetch Call(fun x y E=>Ytn x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
destruct(Yg5A start e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yey s e ev rec MG Sx)Body Fl)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQt.
Module QbQu.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qg1 Qmo.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QZ Qfx QaI QJ QY Qa5 QaR Qab Qak QU.
Import QaF Qfd Qao Qaa Qac FrameIterationWork Qaj Qbd QeR.
Import Parameters.
Import Qbr Qaq QaX Qcw Qeg.
Import SourceSemantics.
Import QZ6 QQ QbCR QbCW QzK QbCa QiP QbI QbCZ Qas Qbv QgA.
Import HostMemory.
Import QqN QbD Qaq QgM QbCg QBu QGm QrA QdY.
Import lemmas.
Import QoA QbCm QiQ Qet.
Import QeN SiteTracker.
Import QbCt QbCs QfH QmF QbES QbCu QbET QbEU Qqn Qbd QaP QaI Qbs QeR QaF Qbm.
Import QaZ Qfd.
Import QDw Qj5 QPa Qkh Qbr QaR Qa5 QRx QvN QgM Qt8 QCi QbD QOr.
Import FrameIterationWork Qer.
Import QHV QOi Qdu QkI QfJ Qwf QwR Qa6 QlQ Qgi QtQ QbZ Qa3 Qarf QqN Q8R QBu QbCR QdY QbCg QGm QrA Qao QbI Qbv Qcq QqB QbDQ QTB QzK Q1j QFO Qom QAk QbF.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qae Qaq QaT QG QZ QU Qaa Qac Qak Qaj QgU Qas QbX Qab Qau Qfq Qa7 Qbb Qir QbDU QV5.
Import list.
Import alist.
Import extra.
Import Qoe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5C {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ywn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcQ Ywn e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yn e hp0 ->w2n hp0<=scratchStart ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Ywn,e)=(o,y) ->YaZ o ->P y/\Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec/\Yn x hp0).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDC e x z ev rec D Bx)|unfold Yn in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YBq Ywn e Q T _(YpQ _ _ Q T YfTM _ M 5)M YfJE _ Ywn mcopy_rule_checked e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfTM,YXW in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ywn e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(cbn;auto);auto.
*unfold Yn in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Vx(Ybs _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfJF in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfTL x z r Cx Body Fl)as ->.
destruct(YfTK x z hp0 Cx Hx Body)as(Hz&Ko).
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
pose proof(YOy _ _ _ _ _ _ Outside Closed RootS(proj1 M)(reached_trans _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybs _ _ _)(Ybs _ _ _)L(Ybs _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yjw e z ev rec)by(apply(Y7B e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
Import QGm QrA QdY QFO.
Lemma Yg5D {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start Ywn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB e ev rec ->Yad e ev ->Y7 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Ywn,e)=(o,y) ->YaZ o ->Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
refine(proj2(Yg5C start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg5E input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB s ev rec ->Yad s ev ->Y7 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfTY input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaY s(n2w 94)).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcA s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YGI _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Ywn FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKL en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Ywn(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5D start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQu.
Module QbQv.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qg1 Qmo.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ Qfx QaI QJ QY Qa5 QaR Qab Qak QU.
Import QaF Qfd Qao Qaa Qac FrameIterationWork Qaj Qbd QeR.
Import Parameters.
Import Qbr Qaq QaX Qcw Qeg.
Import SourceSemantics.
Import QZ6 QQ QbCR QbCW QzK QbCa QiP QbI QbCZ Qas QgA.
Import HostMemory.
Import QqN QbD Qaq QgM QbCg QBu QGm QrA QdY.
Import lemmas.
Import QoA QbCm QiQ Qt8 QHV QCi Qarf Qet.
Import QeN SiteTracker.
Import QbCs Qa5 Qae Qbm QT QU QaZ Qgv QfC QaN QQ QqB Qbb.
Import ProtectedGlobal Qa2 Qaa.
Import QN Qak QaP Qad.
Import alignment.
Import QeN.
Import QiQ.
Import QiP QmF QbET QbEU Qbd QaP QaI Qbs QeR QaF Qbm.
Import QaZ Qfd.
Import QDw Qj5 QPa Qkh Qbr QaR Qa5 QRx QvN QgM Qt8 QCi QbD QOr QgT.
Import FrameIterationWork Qer.
Import QHV QOi Qdu QkI QfJ Qwf QwR Qa6 QlQ Qgi QtQ QbZ Qa3 Qarf QqN Q8R QBu QbCR QdY QbCg QGm QrA Qa2 Qao QbI Qir QqB QbDQ QzK Q1j QFO Qom QAk QbF.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq QaT QG QU Qaa Qac Qak Qaj QgU Qan Qas QbX Qab Qau Qfq Qa7 Qbb QbDU QV5.
Import list.
Import alist.
Import extra.
Import Qan QDn QXH Qoc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yg5F {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ysg e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcQ Ysg e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaB u ev rec ->Yad u ev ->Y7 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaB x ev rec ->YaB z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Ysg,e)=(o,y) ->YaZ o ->P y/\Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjw e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDC e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YBq Ysg e Q T _(YpQ _ _ Q T YfMx _ M 5)M YfNr _ Ysg YfOF e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfMx in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOG x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ysg e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGf Look)as ->.
exact(Y50(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOG x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkR Ysg e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjm x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YOK Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YQX _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk2 _(YkB 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOH x z args Ydb ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfNs in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjw e y' ev rec)by(apply(Y7B e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YSJ Ysg e Q(strlit "stack_push")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkR Ysg e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOJ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbL(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEa y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydbc(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOI(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YQ9(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YSJ Ysg e Q(strlit "pc_add")).
{ unfold YSJ;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOG y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkR Ysg e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjm y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHx y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaH;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOE x z r Q Ysg e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Import QGm QrA QdY QFO.
Lemma Yg5G {F}(start e y:state 64 F)ev rec o:panSem.code start=Yi ->reached QG.entry_call start Ysg e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB e ev rec ->Yad e ev ->Y7 e ->Y5v e ->evaluate(Ysg,e)=(o,y) ->YaZ o ->Yjw e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yy)by(change(w2n Yy)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yg5F start e y ev rec hp0 Yc2 Yc1(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
  Theorem Yg5H input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YaB s ev rec ->Yad s ev ->Y7 s ->Y5v s ->evaluate(Yz,s)=(None,t) ->YdL s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YfW3 input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=YaY s(n2w 32)).
pose proof(Yix _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdcA s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfVz as(cost&R);pose proof YfVy as Fn.
pose proof(YGI _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yly _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Ysg FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKL en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Ysg(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzH en z _ _ _(fun x=>Yjj x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ytn x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaZ o)by(destruct o;exact Flow||contradiction).
destruct(Yg5G start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQv.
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
Import Qhz Qlp Qb8 QbK Qaw QdJ QaI Qa5 FrameIterationWork.
Import Qu3 QfP QaR Qbr QLY Qkh QND QkA QRV Qtn Qcp Qcj Qas QqS Qpj Qcs QxX QhF Qhx Qef Qbn QSk QbN QaM QRm Qap QaA Qqh Qf0 Qw5 Qaj Qee Qaz QMb Qzi Qdu Qbm Qbf QcY Q21 QaJ QbD QgM QbOd QU.
Import Qoj Qhg Qnb QaH Qaa QaU QbL QaG SiteTracker QbO QY QNp QwG Qc1.
Import Qxp QUQ QPW Qgk Qag Qcl Qco Qch Qlw QhK Qak Q2N Qzj Qd3 QTU QZ QT Qea Qao Qam Qmx Qai QdD Qob Qdy Qaf QJ Qab Qcf Quq QN QG Qi7 QZU Qjh Q9Q QbMm Q0l Q6C Qb4 Qqz Qdj Qcc Qjd Qjt Qkk Qc9 Q1n Qhk QQ Qah Qac Qaq QuR Qkp Qjz Qng QjS QcP.
Import Base.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A Qod Q94 QZ Qao Qbn QaG QdD Qzj QjS QcX QcK QcP QAl QcQ Qaj.
Import Parameters.
Import extra.
Import QS8 Q5F Qbj Qdy Qc9 QuR Q1p Q3G QZE QRI QRt QcK Qco Qxe QuA QFK QOl Qa6 Qaw.
Import QlV Qdv QZU QoZ QdH QbE7 QbB3 QbB0 QAA Qea Qjh Qyn QfH Qo0 QdX Qav Qi7 QbB2 Qai QcH Qcf Quq QcP Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Q6T Q2N Q0I Qzi Qjt Qaa QjS QaG QQ Qlw Qd3 QbL QcT QaH QaW Qap Qdu QbD Qaj QdD QZn QG QJ Qaf QN QT Qaq QY QaU Qbm Qgk QUQ Qmx Qao Qag Qcl Qam Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import Q8F Qgk Qgp QCq Qym QZB Q8q QbBW QbBX QbBZ Q92 QbBj QAA Qyn Qrl Qj6 Qch Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qmx Qob Qoj Qo6 QoS QjS QlV Qi7 Qjt QRm Qlu Q6T QdY Qhz QoV.
Import Qfx QtW Qcf QjJ QJS QaD Qaz.
Import Qr8 QjO QaB QL2 QL6 QqU QdI QdN QLL QyR QvS QaL Qmf QGm QrA QUx QHQ Q3o Q3v QX0.
Import Q1X QbO QfP QbEO QUB QE5.
Import QT QN QU Qcd Qa2 Qbz Qbd Qek QkM QaP Qao QaG Qll QaI FrameIterationWork QJ Qab.
Import QmE QaC Qdi Qbs QQ Qag ProtectedGlobal Qco Qae Qad QY.
Import Qds Qhj Qam Qe0 QlD Qmn QmB QdO QZ Qaa Qi0 Qfd QfK Qak QbD Qaq Qbj Qa9 QaU Qac Qh9 Qfu QeR Qmd QfX QbL QaF QnH QaA Qap Qbm Qaj Ql2 QmR Qef QkO QEH QKE QpR QCk Qur QyG QzM QaH Qd3 Qcl Qqh Qcp QDK Qcc Qbn Qtn QLv Qcn QbU Qa6 QQZ QDw Qu3 Qhv QtQ QbZ Qwf Qa3 QbF Qf0 Qea QNb QPa Qgi Qkh Qfb Qcs Qbr QG Qaf Qaw QaR Qah Qb8 Qas QLw QSa Qu5 Q5t QC1 Qj5 QLY Qa5 Qb4 Qkx QuR QWh Qcj QbR Qer QxG Q9a QxS QAi Qg3 QVO QcX QfS Qh7 Qb6 QcH QxY QbEF Qjb Qot QIV QiA QyI Q4Q Qk8 QbK QbEG QbEH QbEI QTQ QbEJ QbEM QLQ QuZ QwR QlQ Q2d QRn QbI Qp3 QaJ QbQC Qnh QuE Q3M QXG QAD Qpm Qtq QbQR Q5S QdE QbQj Qc9 Qai Ql0 QX3 QEr.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qua Qss QC5 Qu3 QcH QfP QAi QlV Qdy Q3G QbQH QbQI Qb4 QbQJ Qtx Qkh Qkx QbQG QfZ Qg1 Qg4 Qmo Qhf Qpc QdL Qb2 Qb6 QbQk Qdv Qm7 Qrt.
Import Q1p Qfx Q0l Q1X QZE QcK Qc9 QG QQ QT QN QJ Qaa Qaw Qah QU QZ QY Qab QdD Qqz Qhk QOl QFK Qx4 Qxe Qw6 Q0o Q93 QNA QEj QNo Qaq QTl Qne Ql0 QXG QuR QE5 Qai Qdj Qco Qaf QuA QRt QRI Qag Qcl QX3 QEr.
Import QaG Qaj Q8S Qnh QgD Qam FrameIterationWork QbU Qer QaF Qcn QlQ Qgi QbZ QaI Qap QaA Qao Qea Qas Qbd.
Import QmI QCO QdE.
Import Relations.
Import Qrf QSY Qbr QCO Qai QcH QaJ Qcs Qp3 Qa5 FrameIterationWork QU QaG Qaa Qbv Qh7 Qer Qa3 QY Qac Q3M QZ QaR Qb8 QbK QmI Qyb Qx9 QaI.
Import Qtq QIV QC1 Qb4 QfP QC5 QB8 Qu5 QbR.
Import panSem.
Import QQL Qbv Qu5 QB8 QbF Qas Qpj QcP Qef Qtn Qao Qaa QZ Qa3 QaH Qab QNb Qcp.
Import lemmas.
Import QT QN QU Qkj Qub QQ QME QJz QaZ QaY Qlv QtD QdP.
Import asm.
Import QPv QpB QeH QBX Qm3 Qnq QpG Qbq Qp5 Qbu QoO Qmb QbQ Qap QaA Qbe Qa1 Qax QeQ Qam QaH QaM Qa6 QlW QsH.
Import QiN QZ Qaa QjM Qas QhP QjF QaO QfC.
Import alignment.
Import Qr6 Qcl QEN Qjk Qsu Qco QuV Qcw.
Import QP5 QSl Qef QkD Qe8 QaG Qds.
Import QK4 QYf QEH Q9m QW8 QqU QgB Qh7 FrameIterationWork Qcn.
Import Qye QdQ Qfd QcE QfK QeR Qbm QaB Qbc Qql QFR QSd QT8 QA9 Qzs Quz Q9K QrP QTh Qbz Ql8 Q7x QbA6 QR9 QbA4 QVa QSB QC0 QTA QbA5 QCh QBl Qus QdY QWn Qn2 QUV QbAB Qi0 Q7o.
Import QKU QrA Qai Qap QaA QT QN Qqy QgT Qam QaY QU QQ QZ QiN Qc2 Qao Qa3 QzO QEY QnV QkN QaM QaH Qa6 QaZ QaO Qpa Qsp QmO Qa1 Qaz QeQ QBY Qld QsO Qcz QcY QE9 Ql5 Qbn Qa4 Qba Qax QeC QcW Qfv Qlm Qak Quc Qvz QFZ QGl Qaf Qac QY Qas Qbv Qcq Qib Qah Qaa QgE Qjm QbL Qox QG QbK QJ QFy QqG QuB QHW QGT QFI Qae Qcc.
Import Qa2 Qc1 QpT Qk6 Qcp Qbi Qbj QzY QFS QGL QdI Qi5 Qb1 Qjq QGK Qag ProtectedGlobal Qau Qa7 Qgg QcI.
Import QJL QdN QEA QKF Qhg QLb Qee QnD QK0 Qmf QzT Qab Qaj QK1 QjG QfE QEO Qqr QlC QaN Qbp Qkm QIs Qcd Qp0 QHk Qaq QbD QCE QF0 QLk QIk QQH QiP Q4W.
Import QR3 QC1 QbI QcM QXG Qbr QlQ Qkx QIV Qhv.
Import finite_map alist.
Import QN QT QJ Qaf QU Qyt QaO QbH QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK QQ QGv QRH QbL Qcw Qr6 Qc1 Qbz Qco QuV QFl QgZ Qj5 QUU Qjk QEN.
Import QdJ Qbo QY Qa5 FrameIterationWork QtV.
Import QnE Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG Qas Q2f Qpq QmT QjR QuM Qsl Qjf QbX QHc QAN Q4c QtU Qs7 Qe7 Qe9 Qs3 Qje QjX Q5m QTI QT6 QpM Qgl Q51 Qkw Q5J Q6o QSX QVC Qak QbQ QZd Q7g QW6 Qoa.
Import Qa5 FrameIterationWork Qvv QyQ QZ Qbe QaR QfC.
Import QAX Qh7 Qa3 QfQ Qhh Qyb QRz QbR Qb5 Qpt QtH Qmz QFH QnE Q6x Qb4 Qgi QX3 Qnc.
Import Qaq Qaf Qcg QlT Qvn QaEv Qk5 Qdj QvB ProtectedGlobal Qqq QcP Qmw QAP Qlu Qav.
Import Qbz QY QaJ QYq Qke QiY QdX Q8h Qad Qax QN QU Qes QpC Qa1 QjM Qbw Qdd Qbq QQ QT Qfz QaB Qnt Qgt Qlx QoH QjU QJ Qo3 Qiz Qpo Qnz Qmu QmA Qdf Qap Qbu Qi2 Qaz QeC Qep QhO QoK.
Import alist.
Import panProps.
Import Ql4 Qqj QoY Qgn QcZ Qo1 Qsv Qsr QfW Qlx QdB Qc8 QmY Qaj Qi8.
Import Qf1 Qrs Qrk QpA Qpw QsK QsU Qt6 QsZ Qs4 Qsh Qs1 Qk7 QtK.
Import QrC ProtectedGlobal QnC QfY Qa2.
Import Qs0 Qrg QkS Qoz Qqw QsE QqX QaN Qn1 QqT QuN Qrm QuF Qu9 Qva Qvh Qt1 Qqd Qbo Qan QlJ Qcm Qlq QoP QcS Qah Qaw QbH QmK QmV Qke Qaq Qci Qcg QgF Qvn QlT QsY QBE Qsu QkP Qbw QvB Qag Qvw Qy8 QAP Qmw QaJ QfT Qa5 QBf QAr QbG QBF QCt QCR QjF QbJ Qep Qwa QrT QaO Qc1 QlR QlW QxK QeQ Qkl QBS Qfu Qwn.
Import MessageFields QjM.
Import QQ9 QmX QGW Qys.
Import QYR Qaf Qav QbN QIH QaV QJd QG QdT Qb2 Qbg QPM Qdj QaI QXw Qc7 QwB QT Qax QU Qaa Qaz Qao QaB QN QQ QdA QaH QaM Qap QaA Qhc Qa1 QaK QZ Qos Qe0 Qy2 Qy5 QuP Qc2 QgP Qbd Qej Qlg QbY QoB QaeJ Q1u QiY QpO QcE QcX Qab QbU Qrh QaZ.
Import FrameIterationWork QnE.
Import QJ QY QbB Qbc Qyy Qai QaW Qas Qnc Q5P Qcj Qcs QjO QHQ Qkx QU6 QUS QOr QLH QyS Qlk QWk QRn QbI QkT QGg QFO QSY Qet Qbv Qcq QRx QvN QlN Qus QM4 QbQl QuZ QLQ QEr QXG QE5 QCO QX3.
Import QbQm Qr8 Qk8 Qcp Q9M Q9N Qad Qae QfK QQC QwR Q9Y QUx Qam QYL Qt8 Qb4O Qb4P QgD QaQ Qb9 QeK Qxw Qbs QrL QaF QlQ QEy QvS QbD7 QUR Qd5 QtQ Qhv Qgi QfI Qru QbF QAk Qfb QbZ QlS QpR QMI QMP QMj QOY Quk Qd6 Qbb QOz Qa6 Qn3 QaY Qfr Q0A Q2y Q2L Qad5 QTJ QCk.
Import BBPc QCI QCk QvS QlQ.
Import QUB QEr Qcj Qcs.
Import Qpy QbQn QwR.
Import BBJump QbQo QEy.
Import BBSwap QbQp.
Import QpH QbQq QCO QgD QpJ QbQr.
Import QpK BBPc.
Import Qpf QbQs QgA.
Import Qoy QbQt QbQu QbQv QXH QkT QE5 QGg Qcq QV5.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yzc(mem:YEr)(ev:word 64):bool:= (w2n(Y8 mem ev 32)mod 32=?0) && (w2n(Y8 mem ev 64)<=?200000000).
Definition Yem {F}(s:state 64 F):=forall ev,YE s ev ->Yzc(memory s)ev=true.
Lemma Yvr {F}(s:state 64 F)ev:Yad s ev ->Y7 s ->Yzc(memory s)ev=true ->Yj s ev 32=Word(Y8(memory s)ev 32) /\Yj s ev 64=Word(Y8(memory s)ev 64) /\ w2n(Y8(memory s)ev 64)<=200000000/\w2n(Y8(memory s)ev 32)mod 32=0/\w2n(Y8(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp&fp' &sp& (Hp&Fp' &Sp) & (_&_&_&FS&SE&_))C.
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp&Fp&Lo&Len&Fit).
unfold Yzc in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as<-.
split;[apply Ybs|split;[apply Ybs|split;[exact G|split;[exact A|lia]]]].
Qed.
  Definition Yg5I {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->~(w2n op=32/\Y5v(dec_clock x)) ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->YbX start y.
Definition Yg5J {F}(start:state 64 F)lower:=Yg4v start lower/\Yg5I start lower.
Theorem Yg5K input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg5J start lower ->Yg54 start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,YaB a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V&Cu&_) &_& (e&c&E&C&_&Low&_)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdL a u ev rec/\Yad u ev) ->YbX start y)by exact(Yg52 start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(Yem(dec_clock x)) ->eval a Yar=Some(ValWord(n2w(Y7W wide)))->YfT8 wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0&rec0&_&_&_&L0&_&_&_&_&Buf0&_).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold Yzc in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ye23;[exists(Y8(memory(dec_clock x))ev0 32);split;[apply Ybs|exact A]|exact G]]. }
destruct AS as(((AML&Pb) &Pw) &Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))as[(Mem&Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite<-E in Fetch.
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvr a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5B input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvr a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5B input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvr a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg58 input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(Yvr a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg5E input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32/\Y5v(dec_clock x)))as[(E&Rd)|NK].
+unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(Yg5H input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.
  End BBCopy.
Module QbQw.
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
Import QN Qao Qb1 Qn2 QbI Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaL Qb8v Qi5 QZ QDO Qno Qbv Qcv Qae QaC Qau Qaji.
Lemma YRv {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yfh bs pl rows n bo arr tx log builder msg fence first s ->YLl s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L) &_).
destruct(YVR s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma Yg5L {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YbD s msg ->YLl s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya6 s child rec ->Yad s child ->Ybi s child msg ->Yfh bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yq a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yq b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya8 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya8 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Y8(memory s)msg 152=Yq a)by(change(theWord(Yj s msg 152)=Yq a);now rewrite WordA).
assert(B:Y8(memory s)msg 160=Yq b)by(change(theWord(Yj s msg 160)=Yq b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia)) (conj(YdAW s hp a child RA Floor)(YdAW s hp b child RB Floor))))))).
Qed.
End QbQw.
Module QbQx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaI QJ QY Qa5 FrameIterationWork Qap QaA QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Q3U Qah Qcs Qbr Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa5.
Import QcM BBPc Qpy QpK QgD QCO QbQo QbQn QbQp QUB QbQq QLQ Qaw Qai Qcj.
  Theorem Yg5M input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j -> (YrS(dec_clock x)y j ->YbX start y) ->YbX start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yg4Q input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yg4U(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg4d false a u Ma Fetch Body La).
+exact(Yg4d true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg4a false a u Ma Fetch Body La).
+exact(Yg4a true a u Ma Fetch Body La).
- destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg4l input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Yma start x Yb7 lower M(Yab guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfT5 a u Ma Arena F81 Body La).
- exact(Yg4t input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Yg4t input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Ysj a b)by(exists ev';exact(conj Act Cell)).
exact(Yg4o a u b Ma Sa Fb Body La).
Qed.
Lemma Yg5N {F}(s t:state 64 F)j:YrS s t j ->YfWC s t j.
Proof.
intros(((([Clean|([Clean|(pc&b&Pc&Fetch&Bad&N86&N87)] &No)] &_) &_) &_) &_);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YfSI).
{ intro I;apply No;exists pc,b;auto. }
unfold YfSI,YfWA in*;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbQx.
Module QbQy.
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
Import Qvk Qau Qae Qnn Qy9 Qb4h Qxr QPg QaL.
  Lemma Yg5O(prior all:list table_instance):exists selected,forall r,List.In r selected<->List.In r all/\Ygm prior(Yq r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(Ygm prior(Yq a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Yr8 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YS2 lo prior/\ forall hp r,Yn s hp ->Ybj s hp r ->Ygm prior(Yq r) ->Yau(YcK x parent)r.
Lemma YMC {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ forall r,List.In r L ->Yau(YcK x parent)r.
Proof.
intros(prior& (rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor&Apart).
destruct(Yg5O prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YxE s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J&Reg).
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QbQy.
Module QbQz.
Import QbOR.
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
Import Qau Qae Qnn Qy9 Qb4h Qxr QaL QbQy Qar.
Definition Yg5P {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior hp r b len c k,Yr8 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ YS2 lo prior/\Yn s hp/\Ybj s hp r/\ Ygm prior(Yq r) /\YfyD s log address(Yq r) /\ YcK s parent b len/\ YV r c k/\w2n b<w2n c+k/\w2n c<w2n b+len.
Lemma Yg5Q {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yj7 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/Yg5P s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&Live&Floor).
destruct(classic(Yg5P s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(YfyG s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs&Trim&Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YU;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0&Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
End QbQz.
Module QbR0.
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
Import QaE Qb4m Qy9 QaQ Qb99 Qxr QbQy Qnn Qb4i QUM QdQ QQ QaC QN Qab.
Local Opaque evaluate Yi.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcK x parent b len ->YGt x tx log b len.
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
Lemma Yg5R {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->YJK x en log -> (forall b len,YcK en parent b len ->YcK x parent b len/\ exists owns,YZ x bs tx msg fence first owns/\owns b len) ->packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior&Rm&Fl&Clear).
exists prior;split.
- apply(YJ6 ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(YeXo x ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YJ6 x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YJ6 w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YJ6 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yer5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old&owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YGt x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf1f x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Ygm prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Yf1h en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End QbR0.
Module QbR1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qex QT QU QZ QPR Qr6 QbME QwZ QcP QQ Qbn Qaq SiteTracker Q5C Qao QN Qc2 QeN QiQ Qye Qac QqW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation body_finish:=(Yh guestFn_finish_child).
Lemma Yg5S {F}(en caller:state 64 F)popped off size:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->lreach body_finish en Ys8 caller ->Ya caller(strlit "out_start")off/\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yh guestFn_finish_child body]in At.
Ltac next_output_binding At v Read:=let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path&_)|(v&Read&Path)]; [discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as<-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFv st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>split;unfold Ya; [rewrite(Yjk(strlit "out_start")tail st _ _ eq_refl At) |rewrite(Yjk(strlit "out_size")tail st _ _ eq_refl At)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.
Theorem Yg5T {F}(en caller:state 64 F)popped off size parent rec:mapped caller ->YH parent ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->lreach body_finish en Ys8 caller -> (size=n2w 0 \/(Y2e parent rec caller/\Yek(w2n rec)(globals caller) /\ forall len,Yj caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(Yg5S en caller popped off size Current Off Size At)as(O&Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp&Order&Req)];[now left|right].
destruct Comp as((mem&len&cap&fp&Mem&Len&Cap&Fp&Upper&Used&_) &_&Ev&_).
destruct Order as(fp' &sp&Fp' &_&Ceiling&Floor);rewrite Fp in Fp';injection Fp' as<-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(Ye1 caller parent 24 mem Ev(Ycm caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.
Theorem Yg5U {F}(en caller:state 64 F)q f args popped off size rec:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size -> (forall s,lreach body_finish en Ys8 s ->size=n2w 0 \/exists parent,YH parent/\Y2e parent rec s/\Yek(w2n rec)(globals s) /\ forall len,Yj s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->lreach body_finish en q caller ->YN q f args ->bulk_f f=true ->YfUT caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YfUU f Bulk)as[->| ->].
{ exfalso;pose proof(Yf0 _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(YfrY _ _ _ _ At Here)as(s&Scope&Copy).
apply(YfrR s caller q _ args rec(Yda _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent&Record&Rest)].
- destruct(Yg5S en s popped off size Current Off Size Scope)as(_&Z).
exists size;split;[exact Z|now left].
- exact(Yg5T en s popped off size parent rec(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))Record Current Off Size Scope(or_intror Rest)).
Qed.
End QbR1.
Module QWv.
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
Import QPR QRD Qr6 Qye QsH QaG Qaa Qao Qbn QZ SiteTracker QbR1 QJ QQ QT QN Qaq Qac Qbv Qcq Qc2 Quz Qzs Qag ProtectedGlobal Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yg5V {F}(en u:state 64 F)q args rec parent:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=Y8(memory en)parent 24 in let off:=Y8(memory en)rec 72 in let size:=Y8(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) -> (forall ds arm s len,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)en Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yj s parent 24=Yj ds parent 24) ->lreach(Yh guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->Yet2 u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(YfrW en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg5S en s rec off size Cur(Ybs _ _ _) (Ybs _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Scope))as Ms.
destruct(YfrQ s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YE s parent).
{ assert(K:keeps_key(strlit "ev")Ynd arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(arm,ds) (Yda _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybs en parent 24). }
pose proof(Ye1 s parent 24 base Es(Ycm s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
rewrite<-(n2w_w2n off)at 1;rewrite(Yo base(w2n off)Fit);lia.
Qed.
Import QaP QJ7 QbI.
Lemma Yg5W {F}(en:state 64 F)parent rec:holds(suspended_output parent rec)(memory en) ->Yad en parent ->0<w2n(Y8(memory en)rec 80) ->scratchStart<=w2n(Y8(memory en)parent 24) /\ w2n(Y8(memory en)parent 24)+w2n(Y8(memory en)rec 72)<dimword 64.
Proof.
intros(_&_&Requested)(fp&Fp&Low&Len&Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QWv.
Module QbR2.
Import QiV.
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
Import QPR SiteTracker QEQ Qr6 QZ QN QT QU.
Open Scope N_scope.
Import QTG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc1 QP5 Qab Qkd.
Lemma Yg5X {F}(e ds:state 64 F)rec parent previous kind msg:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yjd e rec parent previous kind msg ->kind<>n2w 2 ->lreach(Yh guestFn_finish_child)e Yef ds ->Yl ds=Yl(YfL e parent previous).
Proof.
intros Cur(Par&Prev&Tag&_)Other R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfrk _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfrk _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yj e rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(Tp:a=ValWord parent)by(apply(YFv sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>set(entry:=sn)in*;assert(W:Ya entry(strlit "kind")kind/\Ya entry(strlit "parent")parent/\Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);destruct W as(K&Pp&Re);assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);pose proof(YdCx entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YFv _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate].
reflexivity.
Qed.
End QbR2.
Module QbR3.
Import QiV.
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
Import QPR SiteTracker QEQ Qr6 Qjk QZ QN QT QrP QU.
Open Scope N_scope.
Import QTG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yg5Y {F}(e ds:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->lreach(Yh guestFn_finish_child)e Yef ds ->FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfrk _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfrk _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y1k _ _ _ _ SetRec)as(_&Lrec);destruct(Y1k _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(Ymr(strlit "kind")YcA eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma Yg5Z {F}(e:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 -> ~(exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds&w&R&Test&B).
cbn[eval]in Test;rewrite(Yg5Y e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as<-;discriminate B.
Qed.
End QbR3.
Module Q4i.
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
Import QPR Qto QSg QTG SiteTracker QE7 QeN QEQ Qex Qr6 Qjk Quz Qzs Ql8 QA9 QC0 QZ Qao QaG Qaq Qef QeR QQ Qae QN QT QJ QrP QU Qac Qab Qaj QdX Qag Qaz Qnw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg5a:=match Yef with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yg5b:=match Yg5a with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Yg5c:=match Yg5b with Seq _(Seq r _)=>r|_=>panLang.Skip end.
Example creation_set_retdata_shape:Yg5c=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.
Definition Yg5d {F}(x u:state 64 F):= (exists a b c,evaluate(Yir,x)=(None,a) /\evaluate(YWw,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\evaluate(Ypv,c)=(None,u)) \/ (exists a y args body ls rt val z,evaluate(Ydl,x)=(None,a) /\evaluate(Yg5c,a)=(None,y) /\ QJ.entry_call y(strlit "address_to_u256")args body ls rt/\ evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).
Lemma Yg5e {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg5d(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfrl e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg5d.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&Pa3&Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_& ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.
Import Qrn QcY Qbq.
  Definition Yg5f:=fold_left YaEw(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma Yg5g {F}:@read_env F Yg5f.
Proof. exact(Ypf YaEw(@read_env F)(@YaEx F)_ _ YhD). Qed.
Lemma Yg5h {F}(y z:state 64 F)args body ls rt val:code y=Yi ->QJ.entry_call y(strlit "address_to_u256")args body ls rt ->evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y/\globals z=globals y.
Proof.
intros C(vs&_&Look&_)Run;rewrite C in Look.
assert(A:Yg5f(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(Yg5g _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.
  Lemma Yg5i {F}(a y:state 64 F)(parent ew:word 64):code a=Yi ->YE a parent ->YH parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yg5c,a)=(None,y) ->YfRD a y parent/\YRA a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YRA a y).
{ intros k I;refine(Yap k YfRR _(Yg5c,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YfRV)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k YfRR Yg5c));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydgf en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.
  Definition Yg5j:=Eval vm_compute in call_closure 5000[] (Qch.callees YcA).
Definition Yg5k f:=existsb(fun g=>bool_decide(g=f))Yg5j.
Lemma Yg5l {F}(sn mid:state 64 F)r:code sn=Yi ->evaluate(YcA,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yap _ Yg5k _(YcA,sn)C _ r mid E);vm_compute;reflexivity.
Qed.
    Theorem Yg5m {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcA sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YE u parent/\Yg1 u parent/\Yd8T u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg5e e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room&hp&Hp&Hpl).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YE x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yg1 x parent)by(apply(Yfrc mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YrO x parent prev)by exact(YfRk mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg5l sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfRg x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
destruct(YfRd x u parent Px W K)as(Pu&Wu).
exact(conj(YJc _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydl _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg5i a y parent ew(proj1 Ma)(YJc _ _ _ Ka Evx)Fr(YfRZ _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg5h y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfRD x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfRJ _ _ _ _(YfRH _ _ _ Pa)Wy a0 H0). }
assert(K:YRA x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfRY _ _ _ Ka Ky k I). }
destruct(YfRd x w parent Px W K)as(Pu&Wu).
exact(conj(YJc _ _ _ K Evx)(conj Pu Wu)).
Qed.
Theorem Yg5n {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Yg1 e parent ->YrO e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e Yef ds ->memory ds=memory e ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcA sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\exists hp,Yn mid hp/\w2n hp<=scratchStart) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YE u parent/\Yg1 u parent/\Yd8T u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yfrd e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
exact(Yg5m e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q4i.
Module QbR4.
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
Import QPR SiteTracker QE7 QeN QEQ Qex Qr6 Qjk Qye Quz Qzs Ql8 QZ Qao Qaq QN QT QJ QrP QU.
Import QTG QiV Qab.
Import QSg Q4i QA9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yg5o {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(Yir,ds)=(None,a) /\evaluate(YWw,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\u=c/\q=Ypv) \/ (exists a,evaluate(Ydl,ds)=(None,a) /\lreach(Yh guestFn_finish_child)e YuQ a/\u=a/\q=Ypv).
Lemma Yg5p {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ Yg5o e ds q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Ymr(strlit "kind")YcA eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfrT sn mid gwz Test Message Create)as Same end.
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg5o.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.
  Definition Yg5q {F}(x:state 64 F)(q:prog 64)(u:state 64 F):= (exists a b c,evaluate(Yir,x)=(None,a) /\evaluate(YWw,a)=(None,b) /\ evaluate(Yqy,b)=(None,c) /\u=c/\q=Ypv) \/ (exists a,evaluate(Ydl,x)=(None,a) /\u=a/\q=Yg5c).
Lemma Yg5r {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef ds/\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\ Yg5q(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfrl e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(Y1k _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y1k _ _ _ _ SetEv)as(Mev&Lev).
destruct(YfrZ _ _ _ _ SetRec)as(_&Krec).
destruct(YfrZ _ _ _ _ SetEv)as(_&Kev).
pose proof(Ymr(strlit "parent")YcA eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yh guestFn_finish_child)e YcA sn/\Yl sn=Yl e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcA,sn)=(None,mid) /\ lreach(Yh guestFn_finish_child)e Yef d/\memory d=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k)); [|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(YfrV _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfrU e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg5q.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QbR4.
Module QbR5.
Import QWv QTG QRD.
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
Import QN Qao QQ QaP Qb1 Qn2 Qql QbI Qzw QzM Qat QbOW QZ QT Q95 QP5 Qc1 QK4 QeK QfI QXV Qcp QrL Qds QbW.
Import QbR2 QbR3 QiV SiteTracker QSg Qto Qef QaG Qaq Ql8 Qi5 Qac QU QDO QeR.
Import Qae Qr6 Quz QbR4 QC0 QbEi QSB QqN QaU Qb5i QJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yg5s {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Ya6 s child rec ->Yjd s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YV5 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence -> (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "memcpy")args ->Yet2 t args) /\ (forall q t args,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "stack_push")args ->YE t parent/\Yg1 t parent/\Yd8T t parent) /\ (forall q t args body ls rt r z,lreach(Yh guestFn_finish_child)s q t ->YN q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yah r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev&Cur& (ew&Empty) &PS).
pose proof Link as(Par&_&Tag&_).
assert(Word:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Yg1 s parent).
{ destruct PS as(b&sp&cap&fp&top&_&_&_&_&_&_&_&S&T&H&I&J).
destruct Saved as(b' &sp' &cap' &A&B&D&E&F1&F2&F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:YrO s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(R:YH child/\YqJ s child).
{ destruct Joint as(_& (ev&rc&a&b&Fc&_&_& (V&_) & (h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&Rows) &L) &_).
unfold YE in V,Ev;rewrite Ev in V;injection V as<-.
destruct(YVR s h bound child msg old fresh warm a b _ W Group Rows L)as(_&TA&TB).
split;[exact Fc|right;exists h,a,b;split;[unfold Yfp in*;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(Yfrs s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yh guestFn_finish_child)s Yef ds ->memory ds=memory s ->YE ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Yg5X s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YU5 s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Ds))as Mu.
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
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(YfyU head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv&_&Fields).
destruct(proj1(proj1 Gv))as(h&_&_&_&Ptr&_&Hi&_).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(Yg5V s t q args rec parent M Cur Par Fr(Yg5W s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(Yfrp s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match Yfre s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with|or_introl Bad=>False_rect _(Yg5Z s rec kind Cur Tag Kind Bad) |or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(Yg5p s t q args Reach Here)as[Bad|(ds&Ds&Mem&Act&Keys&Prefix)].
{ exact(False_rect _(Yg5Z s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Ds))as Md.
assert(Keep:YE t parent/\parent_fields ds t parent).
{ destruct Prefix as[(a&b&c&Ea&Eb&Ec& -> &_)|(a&Ea&_& -> &_)].
- assert(Acc:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YI _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys Yir _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys YoL _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YJc _ _ _ Ka Ed)as Ae.
exact(conj(YJc _ _ _ Kc Ae)(YfRI _ _ _ _(Roll ds a Ds Mem Ed Keys Ea) (YfRL a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YJc _ _ _(pre_keys Ydl _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed) (proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et&Ft).
assert(Zero:Yj t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yj;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Reach))as Mt.
destruct(YfUg t args body ls rt(proj1 Mt)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock t))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk2 _(YkB 4)(Yh guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+assert(nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YUs en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End QbR5.
Module Q7S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QbL QZ Qfx QaG QaI QJ Qa5 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qer Qam Qcw QaU Qkc QcF Qbs Qae Qad Q2i QQ3 QcK Q6K Q9k Qb5e Q9Z Qpa Qaki Qakh QUk Qyv Qj6 QbJ QdH QbL Qi0.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yg5t(call z:state 64 F)ev len cap rv:mapped call ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YE call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yh guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->reg call ->exists dst,Yj z ev 144=Word dst/\Yj z ev 216=Word len/\ YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\ reg z/\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(YqX ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Ydef call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Yddw call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydds hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,Ydds,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(YetS call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(Yhp call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.
Definition Yg5u(call:state 64 F)ev:=Yj call ev 216=Word(n2w 0) \/exists dst cap,Yj call ev 144=Word dst/\Yj call ev 216=Word cap/\ YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Lemma Yg5v(call:state 64 F)ev(len cap:word 64):mapped call ->YE call ev ->YH ev ->Yg5u call ev ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybb(strlit "ev")144)=Some(ValWord dst) /\ YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst&saved&D&C&A)]Read NZ Fits.
- rewrite(QSB.YUs call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
- rewrite(QSB.YUs call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as<-;exists dst;split;[exact(QSB.YUs call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.
Theorem Yg5w(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YE x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ybb(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybb(strlit "ev")144)=Some(ValWord dst) /\ YetP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty&Empty)Enter call Reuse Run Flow.
pose proof(YEJ x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Yoy(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qyv.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfC val Shape)as(len& ->).
destruct(YcN x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(YqX ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y9k call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yesx _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YDF call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YetR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(Yg5t call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)as(dst&_&_&_&Result);exact Result.
Qed.
End Retdata.
End Q7S.
Module QbR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQq QcF QjV QQ Qae QJ Qab QU Qbs QT Qad.
Open Scope N_scope.
Import Qb90 Qb8z Qqp Qbm.
Theorem Yg5x {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>YbB st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 -> (forall en fin hp ret,reached YEI s(Yh guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yy ->Yn s hp ->Yf1E s en hp ->reg en ->evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->reg fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YEI,s)=(r,t) ->YaZ r ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf19 s t err(proj1 M)Run). }
2:{ exfalso;refine(YdND _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf1G s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(Yhp s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt&W).
split;[exact(Ygs fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QbR6.
Module QbR7.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qa6 QlW.
Local Opaque evaluate.
Import QZ QjF QfC.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qr6 QEN Qsu QJ Qcw Q9e Qaj QyW.
Theorem Yg5y {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->evaluate(Yh guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->exists n(x u:state 64 F),Yj s child 128=panSem.Word n/\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536/\Ya x(strlit "n")n/\code x=code s/\memaddrs x=memaddrs s/\Yx x=Yx s/\Yx u=Yx t/\reached(Yh guestFn_create_finish)s YcQv x/\evaluate(YcQv,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval&z&ReadCode&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval&u&Read&Checks& ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(YcQt p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yh guestFn_create_finish)s YcQv x).
{ pose proof(reached_root(Yh guestFn_create_finish)s)as P.
destruct(YbNY _ _ _ _ _ _ _ _ _ P Run)as(v&end1&V1&P1&E1&_);rewrite ReadCode in V1;injection V1 as<-;rewrite Body in E1;injection E1 as<-.
destruct(YbNY _ _ _ _ _ _ _ _ _ P1 Body)as(v&end2&V2&P2&E2&_);rewrite Read in V2;injection V2 as<-.
lazymatch type of Checks with evaluate(Seq ?a ?b,?st)=_=>pose proof(YcQu a b st u ret eq_refl Checks)as G;pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run a b st st G))as P3 end.
lazymatch type of Later with evaluate(Seq ?a ?b,x)=_=>pose proof(YcQu a b x u ret eq_refl Later)as G2;exact(reached_child _ _ _ _ _ _ P3(seq_right_run a b x x G2))end. }
assert(V:FLOOKUP(locals x)(strlit "n")=Some nval)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Later;cbn[evaluate_body]in Later;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Later.
cbn[evaluate_body eval]in Later;rewrite V in Later;destruct nval as[[n]| | ];try discriminate Later.
cbn[ValWord word_cmp]in Later;rewrite word_lo_w2n in Later;change(w2n(n2w 65536:word 64))with 65536 in Later.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
- cbn iota in Later;rewrite(evaluate_eqn(Raise _ _))in Later;cbn[evaluate_body eval]in Later;destruct(FLOOKUP _ _)in Later;try destruct(_&&_)%bool in Later;discriminate Later.
- exists n,x,u;split.
2:{ split;[unfold x;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|]. split;[exact Small|split;[exact V|repeat split;try reflexivity;try exact Reached]].
cbn iota in Later;rewrite(evaluate_eqn panLang.Skip)in Later;exact Later. }
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);exact(Ym0 _ _ _ _(QU.Ybh st _ _(n2w 128)K)Read)end.
Qed.
End QbR7.
Module QbR8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qaa Qao Qad Qbs Qae QJ QQ QG QN QT Qbz QFK Qvy QPk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yg5z {F}(x t:state 64 F)f args body ls rt r frame hp:let call:=set_locals ls(dec_clock x)in mapped x ->YE x frame ->YH frame ->YpT f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->Yn call hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame call t hp hp/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(Yenf x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhB body call a(proj1 M)(YTd x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End QbR8.
Module QbR9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qavt QaG Qao QPk QcF Qbs Qae QJ QQ QG QT QN Qbw QdH Qak QaU Qd3 Qa2 ProtectedGlobal Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yg60 f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".
Theorem Yg61 {F}(s t:state 64 F)f args p ls rt child r:mapped s ->Yg60 f ->QJ.entry_call s f args p ls rt ->YH child ->YE s child ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yah r ->forall h,Yn en h ->w2n h<=w2n Yy ->alignment.aligned 3 h ->table_heap_frame en t h h/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcN s t f args p ls rt r(proj1 M)ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:Yene p=true/\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YDF en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDF en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
apply(Yay8 en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(err&_&Err& ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YDF en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDF en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yay9 en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yy)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G&Words);unfold Yene in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbP k _(YbL k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yn;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End QbR9.
Module QbRA.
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
Import QJ Qab QT Qfx.
Open Scope N_scope.
Import Parameters.
Import Qab QJ QbD Qdu Qbm QaU.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
  Lemma Yg62(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" -> (forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z) ->Yea root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaZ r ->P t.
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
End QbRA.
