From Candidate Require Import ProofBatch0067 ProofBatch0054 ProofBatch0047 ProofBatch0051 ProofBatch0040 ProofBatch0012 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0007 ProofBatch0013 ProofBatch0024 ProofBatch0003 ProofBatch0023 ProofBatch0045 ProofBatch0046 ProofBatch0055 ProofBatch0068 ProofBatch0039 ProofBatch0028 ProofBatch0038 ProofBatch0034 ProofBatch0025 ProofBatch0052 ProofBatch0041 ProofBatch0053 ProofBatch0049 ProofBatch0069 ProofBatch0090 ProofBatch0065 ProofBatch0074 ProofBatch0062 ProofBatch0056 ProofBatch0058 ProofBatch0057 ProofBatch0037 ProofBatch0071 ProofBatch0021 ProofBatch0001 ProofBatch0070 ProofBatch0010 ProofBatch0042 ProofBatch0029 ProofBatch0026 ProofBatch0032 ProofBatch0060 ProofBatch0036 ProofBatch0035 ProofBatch0020 ProofBatch0043 ProofBatch0061 ProofBatch0059 ProofBatch0004 ProofBatch0073 ProofBatch0022 ProofBatch0014 ProofBatch0050 ProofBatch0075 ProofBatch0018 ProofBatch0008 ProofBatch0063 ProofBatch0077 ProofBatch0066 ProofBatch0083 ProofBatch0084 ProofBatch0082 ProofBatch0081 ProofBatch0005 ProofBatch0033 ProofBatch0064 ProofBatch0009 ProofBatch0030 ProofBatch0072 ProofBatch0089 ProofBatch0086 ProofBatch0087 ProofBatch0076 ProofBatch0078 ProofBatch0080 ProofBatch0031 ProofBatch0017 ProofBatch0019 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith Relations.Relation_Operators Relations.
Module QbOz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauT Q1f QatE QJR QTx QauV QatF QauO.
Theorem Yg3R {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones frame f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->
(forall a,cells frame a ->exists base len,Ycx segments records zones base len/\YB base len a) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Geometry.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7V)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QE3.YQo)by(cbn[QE3.YQo map List.In]in*;tauto).
pose proof(Ye9M f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEr en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEs en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEt en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
assert(EntryDir:YeAk u frame).
{ refine(YeEd u hp directory key segments(YKK records zones)frame bs pl rows n bo arr tx log builder old fresh(YeAp u hp directory segments records zones Dir)A Bound K Fit Words Bl Tx Group _ _ _).
- intros r base len In Sg;apply(proj1(Sep r ltac:(apply in_or_app;now right)base len Sg)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj1(YeC9 _ _ _ _ _ _ R Cell)).
- intros x X;destruct(Geometry x X)as(base&len&R&Cell);exact(proj2(YeC9 _ _ _ _ _ _ R Cell)). }
assert(Setup:forall x,reached cmd u(Yi guestFn_bal_ensure_account)x ->YeAk x frame)by(intros x Here;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE8 false)x ->YeAi x frame)by(intros x Here;apply YeAl;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeEN start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run).
intros x Here;exact(YeEZ cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbOz.
Module QbP0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx QbOz Qne.
Theorem Yg3S {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->exists stop,Yo z stop/\w2n hp<=w2n stop<=w2n Yz/\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") /\
FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals u)(strlit "bs") /\
forall base len a,Ycx segments records zones base len ->YB base len a ->memory z a=memory u a.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7V)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Safe:YjY[]cmd=true/\Yhm cmd=true/\excludes_site Yl1 Ymb cmd=true/\
keeps_key(strlit "bs")Ydm cmd=true/\keeps_key(strlit "ws")Ynm cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)
|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yi guestFn_add_code_change)
|lookup_merge_table_body Look(Yi guestFn_add_storage_write)
|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yi guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Ws).
destruct(Yhw cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)(proj2 Bound))))Run)as(stop&Ptr&Grow).
exists stop;split;[exact Ptr|split;[exact Grow|split;[exact(Yar _ _(proj1 decoder_keeps_ws)(cmd,u)C Ws _ _ Run)|split;[exact(Yar _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run)|]]]].
intros q len a Reg In.
set(frame:=Y6r(YB q len)(memory u)).
refine(Yg3R start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones frame f vs cmd ls rt rv
M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand _ a In).
intros addr Inside;exists q,len;exact(conj Reg Inside).
Qed.
End QbP0.
Module QbP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx QbOz Qne QbP0 QbOs Qjv.
Theorem Yg3T {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->Ycx segments records zones(n2w 88)(w2n bs+80-88) ->YiX start u ->YiX start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand Bs Prefix Own.
destruct(Yg3S start en b u z bs pl rows n bo arr tx log builder hp directory segments records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Dir A Bound Snapshot Operand)as(stop&Ptr&Grow&Ws&B&Keep).
destruct Snapshot as(old&fresh&Bl&Tx&Group&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg3J start u z hp stop bs old fresh _(Ycx segments records zones)
(proj1 Dir)Ptr Grow Bs Bl Group Prefix _ D Byte Ws B Keep Own).
intros r base len I Seg;apply(Sep r);[apply in_or_app;now left|exact Seg].
Qed.
End QbP1.
Module QbP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import alignment.
Import QgN Qdc.
Import Parameters.
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx QbOz Qne QbP0 QbOs Qjv QbP1 QVJ Qd8 Qoh.
Theorem Yg3U {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log builder
hp directory segments records zones floor f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcM u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yz ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->96<=w2n bs ->w2n bs+80<=floor<=w2n hp ->Ywb directory records zones floor ->YiX start u ->YiX start z.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Snap Operand Bs Low Range Floor.
set(prefix:=n2w 88:word 64);set(len:=w2n bs+80-88).
assert(L:w2n prefix=88)by reflexivity.
destruct(Yeaq u hp directory segments records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia) (proj2 Range))as(Directory&Prefix).
refine(Yg3T start en b u z bs pl rows n bo arr tx log builder hp directory(Yeao segments prefix len)records zones f vs cmd ls rt rv M Base Root Names Look Bsite At Run Directory A Bound _ Operand Bs Prefix).
destruct Snap as(old&fresh&Bl&Tx&Group&Sep);exists old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
intros item I q k Sg;destruct(Sep item I q k Sg)as((p&n0&Part&Lo&Hi) &Outside).
split;[exists p,n0;exact(conj(or_introl Part)(conj Lo Hi))|exact Outside].
Qed.
End QbP2.
Module QbP3.
Import Qar.
Import Base.
Import words.
Import panSem.
Import Qa9 Qas QaQ QaH QY Qbq.
Lemma Yg3V {F}(s:state 64 F)bs specs items:List.Forall2(YaR s bs)specs items ->List.NoDup(map Yx items) ->forall x y,List.In x specs ->List.In y specs ->x<>y ->exists r q,List.In r items/\List.In q items/\YaR s bs x r/\YaR s bs y q/\Yx r<>Yx q.
Proof.
intros P;induction P as[|spec item more rest Bind Rows IH];intros Unique x y X Y Ne;[contradiction|].
inversion Unique as[|addr addrs Outside Tail];subst.
destruct X as[<-|X],Y as[<-|Y];[contradiction| | |].
- destruct(Qbq.Ybn s bs more rest y Rows Y)as(pre&q&post&Eq&By).
assert(In:List.In q rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists item,q;split;[left;reflexivity|split;[right;exact In|split;[exact Bind|split;[exact By|]]]].
intro E;apply Outside;rewrite E;now apply in_map.
- destruct(Qbq.Ybn s bs more rest x Rows X)as(pre&r&post&Eq&Bx).
assert(In:List.In r rest)by(rewrite Eq;apply in_or_app;right;left;reflexivity).
exists r,item;split;[right;exact In|split;[left;reflexivity|split;[exact Bx|split;[exact Bind|]]]].
intro E;apply Outside;rewrite<-E;now apply in_map.
- destruct(IH Tail x y X Y Ne)as(r&q&Ir&Iq&Bx&By&Apart).
exists r,q;split;[right;exact Ir|split;[right;exact Iq|auto]].
Qed.
Import Qbd Qae QaI Qaq.
Open Scope N_scope.
Import QarY.
Import QaA Qbs Qcm QbF.
End QbP3.
Module QbP4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QbP3.
Lemma Yg3W {F}(s:state 64 F)bs specs items pre item post row spec peer hp owns:List.Forall2(YaR s bs)specs items ->List.NoDup(map Yx items) ->YdQ s hp owns items ->items=pre++item::post ->List.In row specs ->List.In spec specs ->row<>spec ->Yj s bs(record_offset row)=Word(Yx item) ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer(pre++post).
Proof.
intros Rows ND Group Split Ir Is Ne Slot(_&Bind)Ready.
destruct(Yg3V s bs specs items Rows ND row spec Ir Is Ne)as(x&y&Ix&Iy& ((_&X) &_) & ((_&Y) &_) &Diff).
rewrite Slot in X;injection X as Ex;rewrite Bind in Y;injection Y as Ey.
destruct(Y4k s hp owns items Group)as(G&_).
assert(E:peer=y)by(apply(Ya8 s hp hp peer y Ready(proj1(G y Iy)));congruence).
subst peer;rewrite Split in Iy;apply in_app_or in Iy as[L|[E|R]];[apply in_or_app;auto|subst y;congruence|apply in_or_app;auto].
Qed.
End QbP4.
Module QbP5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QA7 QbP4 QG Qaf QJ Qaa Qab.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Theorem Yg3X {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder br tr dst src ret:let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
mapped start ->reached QG.entry_call start union_body s ->Ya1 s bs pl rows n bo arr tx log builder ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->record_offset br<>32 ->record_offset br<>72 ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros owns M At(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique0&Group&Bounds)Bin Tin Sizes NotSt NotIx D S Dst Src Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(Subset:forall r,List.In r old ->List.In r(old++fresh))by(intros;apply in_or_app;auto).
assert(OG:YdQ s hp owns old)by(split;[intros r I;exact(proj1 Group r(Subset r I))|intros r q I J;exact(proj2 Group r q(Subset r I)(Subset q J))]).
assert(ND:List.NoDup(map Yx old))by(rewrite map_app in Unique0;now apply NoDup_app_remove_r in Unique0).
destruct(Ybn s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Ye6K start s hp owns pre item(post++fresh)other M At ltac:(congruence)ltac:(congruence)Peer
ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Peers:forall spec peer,List.In spec(block_rows++[YaF]) ->br<>spec ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer(pre++(post++fresh))).
{ intros spec peer Member Ne Slot Ready0.
pose proof(Yg3W s bs _ old pre item post br spec peer hp owns Block ND OG OldEq Bin Member Ne ltac:(congruence)Slot Ready0)as InP.
apply in_app_or in InP as[L|R];apply in_or_app;[now left|right;apply in_or_app;now left]. }
assert(StIn:List.In storage(pre++(post++fresh)))by(apply(Peers(Build_record_table 32 20 24 32));[cbn[block_rows List.app List.In];tauto|intros ->;apply NotSt;reflexivity|exact St|exact Ready]).
assert(IxIn:List.In index(pre++(post++fresh)))by(apply(Peers YaF);[apply in_or_app;right;now left|intros ->;apply NotIx;reflexivity|exact Ix|exact(proj1 Link)]).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg30 start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yar _ _(proj1 decoder_keeps_ws) (union_body,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- exact(Yar _ _(proj1 block_pointer_after_init) (union_body,s)(YP _ _(proj1 M)_ _ At)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold Ybq;right;right;right;right;right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];apply(Keep b len addr);try exact Cell;right;[exists storage|exists index];auto.
Qed.
End QbP5.
Module QbP6.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QDK QU3 QXK QMm QWo QbP5 Qank Qjv.
Theorem Yg3Y {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder off:mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(YNh off,s)=(None,t) ->YiX initial s ->YiX initial t.
Proof.
intros M At In G Run Own.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeII off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
apply(Ytv initial end_ t Exit).
apply(Yg3X initial en end_ bs pl rows n bo arr tx log builder br tr(Yx target) (Yx source)val M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width);try assumption.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- rewrite Bo;cbn[List.In]in In;intuition congruence.
- exact(Ytv initial s en Entry Own).
Qed.
End QbP6.
Module QbP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QDK QU3 QXK QMm QWo QaB Qjm Qbj.
Local Abbreviation body:= (Yi guestFn_merge_tx_into_block).
Import QbP6 Qank Qjv.
Theorem Yg3Z {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder storage rv:mapped initial ->reached QG.entry_call initial body s ->Ya1 s bs pl rows n bo arr tx log builder ->96<=w2n bs ->Yan s tx 32 storage ->Yj s storage 24=Word(n2w 0) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YiX initial s ->YiX initial t.
Proof.
intros M Root G Prior Slot Count R Own.
assert(Start:reached body s body s)by(apply reached_root).
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached body s(YNh off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);pose proof(Yg3Y initial st mid bs pl rows n bo arr tx log builder off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Own)as NextReplay;destruct(YeIJ initial st mid bs pl rows n bo arr tx log builder(n2w 88)storage off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G ltac:(reflexivity)Prior Slot Count Run)as(New&NewSlot&NewCount&K);clear Own G Slot Count K At;rename NextReplay into Own,New into G,NewSlot into Slot,NewCount into Count end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached body s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>assert(Outer:YpO u)end.
{ exists tx,storage;destruct G as(h&old&fresh&_&_&_&_&_&_&T&_);exact(conj T(conj Slot Count)). }
exact(Ytv initial _ t(Ye6Q _ t rv Outer R)Own).
Qed.
End QbP7.
Module QbP8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QZq QY9 Qxz QLz Qcy QX8 QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QT7 QE3 QgV QE2 Q1e QHq Qar QUK Qew Q0S QB8 QyY Q0D QMm Q0T.
Import alignment.
Import Qvj Q0i Q1g QTx Q1h QOE Qb9 Qcj QXQ Qaz QkB Qdh Qfd Qhz Qep Qd8 Qig Qac.
Import Qez QbOv QbOy QbP2 QbP7 Qjv Qank.
Theorem Yg3a input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(Ybm,en)=(None,fin) ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)+80<=floor ->YiX start en ->YiX start fin.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Group Pin Catalog NibFloor SpongeFloor PrefixBound Own.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y4a en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YP _ _ C _ _ B)as Cb.
destruct(YeCh b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybn en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YTb en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>YiX start y/\Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact(Ytv start en(Yl en)eq_refl Own)|];split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YFD YbB b Q Ydk).
{ intros x out r It Body Good Init.
pose proof Init as(_&Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLL Ydk x Q Cx(fun _=>false)account_scan_writer(YeCi _ x Q Cx _)ltac:(intros q X;discriminate X)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(InitialReplay&Gu&Pu&Present&Cell&Current).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&AlignU&LimitU&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:YiX start result/\exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
YcM result top directory more rs zs/\YlB result top bs pl rows n bo arr tx log builder more rs zs/\
Ya1 result bs pl rows n bo arr tx log builder/\
YqP result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory result a=memory u a) /\YLj u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
split;[exact(Yg3Q start u result bs pl rows n bo arr tx log builder v Mu Gu Key KeyLow KeyEnd Run(Ytv start(Yl u)u eq_refl InitialReplay))|].
destruct(YeDv u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
split;[exact(Yg3M input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor(Ytv start(Yl u)u eq_refl InitialReplay))|].
destruct(YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib 0 b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge(N.le_0_l _)B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
assert(Query:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
split.
*refine(Yg3U start en b u result bs pl rows n bo arr tx log builder h directory parts records zones floor f vs cmd ls rt v M(Yae _ _ _ D)ToMerge Names Lookup B Under Run Dir AlignU _ Snapshot Query BsU ltac:(lia)ltac:(lia)HeapFloor(Ytv start(Yl u)u eq_refl InitialReplay));lia.
*refine(YeEw start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Query). }
destruct Change as(Replay&top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact(Ytv start result(Yl result)eq_refl Replay)|];split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkG YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(ReplayM&Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
apply(Ytv start z fin Last).
refine(Yg3Z start tail z bs pl rows n bo arr tx log builder tab val M(Yn _ _ _ _ _ _ ToMerge E)ltac:(change(Ya1(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm)ltac:(lia)ltac:(change(Yan(Yl tail)tx 32 tab);rewrite EqTail;exact Slot32)ltac:(change(Yj(Yl tail)tab 24=Word(n2w 0));rewrite EqTail;exact Zero)TailRun _).
apply(Ytv start(Yl mid)tail);[rewrite FrameId;exact EqTail|exact ReplayM].
Qed.
End QbP8.
Module QbP9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg QaV QLW QsV QbOh QbOj QiQ QDk Qcy QbOk QaB Qaf QJ QaZ.
Local Abbreviation opt:= (Yi guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qav QbOl QbOY QbOm QG Qai.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Theorem Yg3b input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry opt s ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Ya1 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros D start Root Opt Prior Saved G Low Fit Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Opt)as At.
apply(Yg3B start s t bs pl rows n bo arr tx log builder key rv(path_mapped _ _ _ _ M At)G Low Fit Arg);try assumption.
intros before last v Visit _ _ Ready End _.
destruct(Yg2o input ctxt s0 k entry _ before D Root(Yn _ _ _ _ _ _ Opt Visit))as(nib&Now&Initial).
exact(Yg3D input ctxt s0 k before last nib v D(Yn _ _ _ _ _ _ At Visit)Initial Now Prior Saved End Ready).
Qed.
End QbP9.
Module QbPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qad Qae QQ QU Qbc QBA Qtq Qfu Qam.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QxK QAc Qc5 QbJ QaB QaS Qag Qqq QHX Q28 Q1U Qfj Qdk QvJ QJ Qaf Qab Qne Qfc QagR Qjv QanY Qank.
Theorem Yg3c {F} root(start owner s t:state 64 F)ret:mapped s ->reached root start(Yi guestFn_get_account)s ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(forall args ls rt val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->lookup_code(code s)(strlit "get_account_optional")args=Some(Yi guestFn_get_account_optional,(ls,rt)) ->reached root start(Yi guestFn_get_account_optional)(set_locals ls(dec_clock s)) ->evaluate(Yi guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->YiX owner z) ->YiX owner t.
Proof.
intros Map Site Run Optional.
rewrite Yv1 in Site,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(args&pc&ls&rt&val&z&last&A&L&At&Get&Next&Tail&Exit&_).
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)Fn L)as ->.
pose proof(Optional args ls rt val z A L At Get)as Z.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Ytv owner z b eq_refl Z)as B.
pose proof B as((hp&ws&lo&hi&bs&storage&Hp&Hi&_) &_).
destruct(YaD(If Yqz Ygj panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
apply(Ytv owner u t Exit).
destruct(Yqs _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|exact B].
assert(Mb:mapped b)by exact(YQ _ _ _ _ Get Map).
destruct(YpQ _(YsP(w2n hp))_(YbVk(w2n hp))Ygj eq_refl b u None Mb(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
pose proof(Yar _ _(proj1 decoder_keeps_ws) (Ygj,b)(proj1 Mb)eq_refl _ _ Call)as WS.
pose proof(Yar _ _(proj1 block_pointer_after_init) (Ygj,b)(proj1 Mb)eq_refl _ _ Call)as BS.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory b a)by(intros a Old;apply(YcaX b u hp Mb Hp Hi Call);lia).
apply(Ydub owner b u hp Hp D WS BS W B).
exact(Ydu2 owner b u hp stop Hp H(proj1 Bounds)(proj2 Bounds)D Byte WS BS W(proj1 B)).
Qed.
End QbPA.
Module QbPB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg QaV QLW QsV QbOh QbOj QiQ QDk Qcy QbOk QaB Qaf QJ QaZ.
Local Abbreviation opt:= (Yi guestFn_get_account_optional).
Import SourceSemantics.
Import Qaa Qaj Qab Qav QbOl QbOY QbOm QG Qai.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Import QbP9 QbPA.
Theorem Yg3d input ctxt s0 k entry s t bs pl rows n bo arr tx log builder key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start withdraw entry ->reached withdraw entry(Yi guestFn_get_account)s ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Ya1 s bs pl rows n bo arr tx log builder ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros D start Root Visit Prior Saved Gr Lo Hi Arg Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Visit))as Ms.
apply(Yg3c withdraw entry start s t rv Ms Visit Run).
intros args ls rt val z A L At Get.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Arg;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch type of Get with evaluate(_,?en)=_=>exact(Yg3b input ctxt s0 k entry en z bs pl rows n bo arr tx log builder key val D Root At Prior Saved Gr Lo Hi eq_refl Get(Ytv start s en eq_refl Own))end.
Qed.
End QbPB.
Module QbPC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 QaD QgU Qcq QbOm.
Theorem Yg3e {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya1 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n log ->Yo s hp ->Yo t next ->w2n hp<=w2n next<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->Yxo s t hp log ->YiX start s ->YiX start t.
Proof.
intros(h&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Log Hp Next Span D Byte W B Journal((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&WsEnd&Ws&_&Bg&Fit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in Bg;injection Bg as<-. unfold Yo in Ptr,Hp,Old,H;rewrite Hp in Ptr,Old,H;injection Ptr as<-;injection Old as<-;injection H as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaF]) ->Yan s bs(record_offset spec)(Yx peer) ->Ybd s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybn s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y4k s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya8 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaF index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Away:forall row,List.In row old ->forall a,Yg2x row a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros row In a(b&len&Seg&Cell)Contact.
destruct(proj1 Group row ltac:(apply in_or_app;now left))as(_&Apart).
pose proof(Apart log YJ b len ltac:(left;right;right;right;left;right;auto)Seg)as Dis.
unfold YB in Cell;unfold YV in Dis;lia. }
apply(Yg30 start s t hp next ws lo hi bs storage index Next Span Layout Order Ix Link IdxSize D Byte W B).
intros a[Control|[S|I]].
- apply Journal;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply Journal;[exact(proj2(Yg3C s hp storage a Ready S))|exact(Away _ StIn a S)].
- apply Journal;[exact(proj2(Yg3C s hp index a(proj1 Link)I))|exact(Away _ IxIn a I)].
Qed.
End QbPC.
Module QbPD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab QAD Qaam Qay Qb1 Qauq QbPC QbOg Qank Qjv Qbq.
Theorem Yg3f {F}(start s t:state 64 F)bo arr idx w key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")(w_wr w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->YiX start s ->YiX start t.
Proof.
intros M State Passive Log Lo Bound T K V Run Own.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYF(Yi guestFn_jset)s s t hp(w_log w)(w_wr w)key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y2z s en).
{ intros k Mem;rewrite G;cbn[YwN List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4S s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeFg s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(WS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BS:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg3e start s en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder hp next Passive Log H Hn Span D B WS BS Write Own)as Pre.
pose proof In as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
pose proof Entry as(_&_&_&_&_&_&Room&_).
assert(Fit:w2n(w_bs w)+80<=dimword 64)by(pose proof(w2n_lt(w_ts w));lia).
apply(Ytv start fin t Frame).
exact(Yg37 start en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder spec(w_wr w)key val rv Entry Member(proj2 Wr)(path_mapped _ _ _ _ M Site)Te Ke Ve
ltac:(change(w2n key+20<=dimword 64);lia)(Yxw(w_bs w)pl rows n(w_log w)bo arr builder(w_ts w)key 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)Fit)Call Pre).
Qed.
End QbPD.
Module QbPE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qac Qad Qan QaI QgT Qu7 Qas.
Open Scope N_scope.
Import QanV Ql7 Qcp QY QU Qbh QjS QanX QeQ Qa3 Qaq QZ Qank Qjv QbOb Qane QaQ QbOc Qa9 Qbd QbQ Qb1 Qae.
Import alignment.
Import QN QT QbOd QTb QuY Qad0 QQ QgH QZ QU Qaq Qag Qne Qfj Qa3 QfF.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QaW Qbs Qcm Qf6 Qbq Qb9 QfV QiS QbA Qa9 Qeb QbOg Qaw QRF QAD Qaam Qbe QbJ QgG QWn QaZ QaB Qak QdI.
Section Commit.
Context {F:Type}(P:state 64 F->Prop)(addr:word 64).
Hypothesis Data:Yd4j P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YEf TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yi guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Local Lemma frame s t:Yl t=Yl s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma set_call s t val e1 e2:mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yzu(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd4p s t(strlit "set_account")e1 e2(Yi guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YaD(YEf TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(YjL _ _ _ _ End))(Put en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(frame s en Entry W)K Va Call)).
Qed.
Local Lemma Yg3g s t ret:mapped s ->P s ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A Run.
destruct(YaD(Yzu(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&ClearRun&Rest).
destruct(Yd4o s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A ClearRun)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(frame fin u Exit(Clear en fin v Me(frame s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ ClearRun);exact A).
destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(frame z t(YjL _ _ _ _ End));exact(set_call u z(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ ClearRun M)U Ku eq_refl SetIt).
Qed.
Theorem Yg3h s t val ret:mapped s ->P s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yi guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaD(Yzu(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_call s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Write);exact A).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(YjL _ _ _ _ End)).
destruct(Yqs _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4o b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yi guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(frame fin z Exit(Yg3g en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QbPE.
Module QbPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qbm Qru Qon QaZJ Qd7 Qhc QY QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab QAD Qaam Qay Qb1 Qauq QbPC QbOg Qank Qjv Qbq QbPD Qaal QbO5 QbPE QA4 QWn QdI Qac QanX Qar.
Section CommitReplay.
Context {F:Type}(start:state 64 F) (pl rows n bo arr idx:word 64)(w:withdrawal_addresses)(builder:builder_region).
Local Definition group(s:state 64 F):=Ya1 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Local Definition P(s:state 64 F):=withdrawal_tables s bo arr idx w/\group s/\YiX start s.
Local Lemma stable:Yd4j P.
Proof.
intros s t Mem G D B(St&Gr&Live&O);split;[exact(Yd4k bo arr idx w s t Mem G D B St)|split;[apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite Mem,G|exact D|exact B]|split]].
- apply(Ydty start s t Mem D B);[intros;now rewrite G|exact Live].
- apply(Ydua s t);try now rewrite G.
+intros bs off tab _ _(Dom&Field);split;[now rewrite<-D|unfold Yj in*;now rewrite Mem in Field].
+exact O.
Qed.
Local Lemma put s t e1 e2 key val:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->P s ->eval s e1=Some(ValWord key) ->eval s e2=Some(ValWord val) ->evaluate(YEf TransactionWrite e1 e2,s)=(None,t) ->P t.
Proof.
intros Log Lo Hi M(St&Gr&Own)E1 E2 Run.
split;[exact(Yd4n s t bo arr idx w TransactionWrite e1 e2 key val M St Lo Hi E1 E2 Run)|split;[exact(Yg1n s t bo arr idx w TransactionWrite e1 e2 key val pl rows n builder M St Gr Lo Hi E1 E2 Run)|]].
pose proof St as(_&_&_&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Wr&_).
assert(Dst:eval s(YEg TransactionWrite)=Some(ValWord(w_wr w)))by(eapply YB7;[exact Ts|exact Wr]).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YEg TransactionWrite;e1;e2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,E1,E2 in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>let fin:=match goal with|- YiX _ ?fin=>fin end in exact(Ytv start z fin eq_refl(Yg3f start en z bo arr idx w key val rv pl rows n builder M(Yd4k bo arr idx w s en eq_refl eq_refl eq_refl eq_refl St)Gr Log Lo Hi eq_refl eq_refl eq_refl Body(Ytv start s en eq_refl Own)))end.
Qed.
Theorem Yg3i s t key val ret:w2n(w_bs w)+80<=w2n(w_log w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->withdrawal_tables s bo arr idx w ->group s ->YiX start s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yi guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->YiX start t.
Proof.
intros Log Lo Hi M St Gr Own Arg V Run.
assert(Empty:forall u z rv,mapped u ->P u ->evaluate(Yi guestFn_destroy_storage,u)=(Some(panSem.Return rv),z) ->P z).
{ intros u z rv Mu H Eval;pose proof(YPy u z rv Mu(Yd4i _ _ _ _ _(proj1 H))Eval)as Same;injection Same as Mem G.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(stable u z Mem G D B H). }
exact(proj2(proj2(Yg3h P key stable(fun u z e1 e2 v=>put u z e1 e2 key v Log Lo Hi)Empty s t val ret M(conj St(conj Gr Own))Arg V Run))).
Qed.
End CommitReplay.
End QbPF.
Module QbPG.
Import Qaa QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbPB QbOH QbPF Qank QanY Qjv.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Theorem Yg3j input ctxt s0 k out entry s t bo arr idx w addr rv pl rows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry credit_body s ->let layout:=ActiveLayout pl rows count builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->YiX start s ->YiX start t.
Proof.
intros D start Out Parent Site layout Input Log Order Lo HiKey Akey U P Run Own.
pose proof(Yn _ _ _ _ _ _ Parent Site)as All.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo All)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4b,b)=(Some(panSem.Return rv),fin))in Rest.
pose proof(Yn _ _ _ _ _ _ Parent Next)as NextO.
clear Next;rename NextO into Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr 0 ret D Out(Yn _ _ _ _ _ _ Parent Enter) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
apply N.le_0_l. }
lazymatch type of Look with evaluate(_,?en)=_=>pose proof(Yg3d input ctxt s0 k entry en z(w_bs w)pl rows count bo arr(w_ts w)(w_log w)builder addr ret D(Yn _ _ _ _ _ _ Out Parent)Enter U P(proj2 Input)ltac:(unfold sourceBase in Lo;lia)ltac:(lia)eq_refl Look(Ytv start s en eq_refl Own))as Rz end.
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye8c&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YY1 YV6 b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdVt b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YV6 u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSR _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwT st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwT mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4d st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVr b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwN List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- exact Logic.I. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybl _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzu(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4p mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Rb:YiX start b)by exact(Ytv start z b eq_refl Rz).
destruct Fm as(Gl&Older);assert(Hn:Yo mid(Yab hp(n2w 56)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals b)(strlit "ws"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Bs0:FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Rmid:YiX start mid).
{ apply(Ydub start b mid hp H Dom Ws Bs0 Older Rb).
exact(Ydu2 start b mid hp _ H Hn ltac:(lia)(proj2 Range)Dom Byte Ws Bs0 Older(proj1 Rb)). }
pose proof((complete_tables_at_frame_layout layout)mid en bo arr idx w Entry Sm)as Sen.
apply(Ytv start f t(eq_trans End(eq_trans Finish(eq_trans(YjL _ _ _ _ R)Exit)))).
exact(Yg3i start pl rows count bo arr idx w builder en f addr hp v Log Lo HiKey Me(proj1 Sen)(proj2 Sen)(Ytv start mid en Entry Rmid)K Val Ev).
Qed.
End QbPG.
Module QbPH.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbOH QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QbPG Qank Qjv Q0l.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Theorem Yg3k input ctxt s0 k out entry s t bo arr idx w rows j count pl envrows n builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdraw_credit_call s ->let layout:=ActiveLayout pl envrows n builder in
withdrawal_complete_tables_layout layout s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Ygr rows(n2w j)44) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(withdraw_credit_call,s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros D start Out Parent Site layout State Log Order Lo Size Active Row U P Run Own.
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yh)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent Site)))).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybe s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached withdraw entry credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzu;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
lazymatch goal with|- YiX _ ?fin=>apply(Ytv start z fin eq_refl)end.
exact(Yg3j input ctxt s0 k out entry en z bo arr idx w addr v pl envrows n builder D Out Parent Path((complete_tables_at_frame_layout layout)s en bo arr idx w eq_refl State)Log Order Begin End eq_refl U P Body(Ytv start s en eq_refl Own)).
Qed.
End QbPH.
Module QbPI.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Import QanZ Qanc Qah2 QcR Qana Qanb Qet QanQ QH2 Qand Qanl Qjv Qank QbI.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Import Qfw Qanj QU.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Definition Yg3l f:=bool_decide(f=strlit "create_ether" \/f=strlit "incorporate_tx_into_block").
Local Definition allowed f:=bool_decide(f=strlit "state_fresh_tx") ||returning_frame_reader 8 f||Yg3l f.
Local Definition journal(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.
Lemma Yg3m {F}(start s t:state 64 F)e r:evaluate(Assign Global(strlit "journal_n")e,s)=(r,t) ->YiX start s ->YiX start t.
Proof.
intros E Own;destruct Own as[Live Order];pose proof Live as(hp&ws&lo&hi&bs&storage&Ptr&Bound&_).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;try exact(conj Live Order).
lazymatch goal with|- YiX _ ?fin=>apply(Ydub start s fin hp Ptr eq_refl);try reflexivity;try exact(conj Live Order);apply(Ydu2 start s fin hp hp Ptr);try reflexivity;try exact Bound;try exact Live end.
all:try(unfold Yo in*;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
all:try(intros;reflexivity).
all:match goal with|- ?G=>idtac G end.
Qed.
End QbPI.
Module QbPJ.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbOH QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa Q0l QbPH QbPI Qjv QanX Qank.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Theorem Yg3n input ctxt s0 k out entry s t bo arr idx w rows j n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->reached withdraw entry withdrawal_iteration s ->let layout:=ActiveLayout pl envrows count builder in(withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(withdrawal_iteration,s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros D start Out Parent Site layout W Log Order Lo Span Live Rows Iw U P Run Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yyq _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuA s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yyq _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOD)=_=>set(b:=YOD)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Parent A2)))).
destruct(Ye8e _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya3 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygr rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(At:reached withdraw entry withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(E:YiX start en).
{ destruct(Ytv start s b eq_refl Own)as(Lb&Ob);split.
- apply(Ydty start b en Mem Dom Byte);[intros;now rewrite G|exact Lb].
- apply(Ydua b en);try now rewrite G.
+intros bs off tab _ _(H&V);split;[now rewrite<-Dom|unfold Yj in*;now rewrite Mem in V].
+exact Ob. }
pose proof(Yg3k input ctxt s0 k out entry en mid bo arr idx w rows j n pl envrows count builder D Out Parent At We Log Order Lo Span Live R U P Credit E)as Mid.
destruct(Ya3 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Yg3m start mid after _ _ Clear Mid)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply(Ytv start z);[reflexivity|]. exact(Ytv start last _ Exit(Ytv start after last F Cl)).
Qed.
End QbPJ.
Module QbPK.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ QbOG QZj QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QbOH QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa Q0l QbPJ Qank Qjv.
Local Abbreviation withdraw:= (Yi guestFn_process_withdrawals).
Theorem Yg3o input ctxt s0 k out entry bo arr idx w rows n pl envrows count builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw entry ->let layout:=ActiveLayout pl envrows count builder in
w2n(w_bs w)+80<=w2n(w_log w) ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->forall s t j,reached withdraw entry(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros D start Out Parent layout Log Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Own;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Own].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out(Yn _ _ _ _ _ _ Parent Here) ((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
pose proof(Yg3n input ctxt s0 k out entry(dec_clock s)mid bo arr idx w rows j n pl envrows count builder D Out Parent Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Log Order Lo Size Live Rows Iw U P Body(Ytv start s(dec_clock s)eq_refl Own))as Kept.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhO(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Kept).
Qed.
End QbPK.
Module QbPL.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QG QT QJ QDP QWW QWK.
Open Scope N_scope.
Theorem Yg3p input ctxt s0 k entry p s bo arr idx w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)entry ->reached(Yi guestFn_process_withdrawals)entry p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)+80<=w2n(w_log w).
Proof.
intros D start Root Site Tables.
destruct(Y9a s bo arr idx w Tables(YNP input ctxt s0 k entry p s D Root Site))as(Key&Above&_).
rewrite<-Key in Above.
destruct Tables as(hp&a&d&e&_&_&_&_&_&_&_&_&_&Ahead&_);lia.
Qed.
End QbPL.
Module Q1N.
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
Import QG QN QT QJ QQ Qab Qad Qae QcK QbQ Qd4 QaQ QaW QaKS Qc2 QPP QaN7 Qay QaH Qbm Qof Qeb Qac QU Qaw Qdn Qda QaB Qan Qcz Qem QkR Qau QbI Qa7 Qag QaM Qai Qcw Qax Qix QfR QbE QHX QdQ Qgh Qdy Qaf Qaa QcQ QcC QaRE QiH Qdm QaRF.
Import words.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy Qvb Qem QaYJ QaYL QAe QvB Qag QaYI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcE Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcA s limit ->YcA t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(Yqk s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Import Qanl Qank Qjv.
Theorem Yg3q {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc2.fresh_tx_call s ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->YiX start s ->YiX start t.
Proof.
intros M B Site U P Run Own;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y8 s).
{ refine(YkO fresh_tx_site start s Qc2.fresh_tx_call 0(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>lazymatch goal with|- YiX _ ?fin=>exact(Ytv start z fin eq_refl(Ydue start en z v Ms Arenas Exec(Ytv start s en eq_refl Own)))end end.
Qed.
End Q1N.
Module QbPM.
Import QWK QWW.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY QRX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv Qaf QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QDk QiQ Qcy QaV Qaa Qof QfX Qao Qco Qcs QdA Qcn Qgc Qgn QaZF.
Import SourceSemantics.
Import Qcz Qkn QasC QuU QbT Qaj.
Local Opaque guestAst Yh.
Import QasD QD1 Qqq Qfc Qaah QMh QgA Qbc QaC QaB QdI Qi6 Qpm Qbm.
Import QaB QgA Qad QagP QgG Qfc Qac Qbe Qaai Qon QGG QasG Qaw QJ QaX Qd7.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import QasH QasI QasJ QaL Qda QasK Qg5 QaIm Qak QaN.
Import alist.
Import QasL QasM QiP Qa0 QdP QZ2 Qds QaY QrH QKN QjR Qem QeR QTq Q0W Qq9 Q0F Q0l Qarb QZj QXn QeE QbO3 Qb1 Qbs.
Import QHq Qib Qar.
Import QL7 QmQ Q0G Q0e Qez Qdh Qep Qd8 Qig QNl QaZ8 Qaz QbP8 QbPK QbPL Q1N Qank Qjv QbOY Qu7 QdD.
Theorem Yg3r input ctxt s0 k out s t bo arr idx pl rows n bs rv cell hp directory parts records zones keybuf floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_withdrawals)s ->YFw s bo arr idx ->withdrawal_inputs s pl rows n bs ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->evaluate(Yi guestFn_process_withdrawals,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord cell) ->YHA s bs pl rows n bo arr ->YcM s hp directory parts records zones ->Y2R s hp bs parts records zones ->Ywb directory records zones floor ->w2n arr+128<=floor<=w2n hp ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n(YE bs)+64<=w2n arr+128 ->Ycx parts records zones bs 80 ->Ycx parts records zones cell 8 ->Ycx parts records zones keybuf 64 ->Ycx parts records zones(YE bs)52 ->YiX start s ->YiX start t.
Proof.
intros D start Out Site O(Pl&Bs&Low&Plend&Rlow&Rend&Rslot&Nslot)U P Run Wcell
InputIndex Dir Views HeapFloor FloorRange BufName SkEnd BRegion CellRegion BufRegion SkRegion Own.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YaD Qc2.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
pose proof Own as((oldhp&ws&lo&hi&base0&storage&Old&Layout) &Ord).
pose proof Layout as(_&_&Above&BefWs&_&Ws&Registry&Base0&_&_&Storage&_).
rewrite Wcell in Ws;injection Ws as<-. rewrite Bs in Base0;injection Base0 as<-.
destruct(Ord _ _ _ Wcell Bs Storage)as(CellEnd&_).
assert(Front:w2n YG<=w2n cell)by lia.
pose proof(Yg3q start s mid M Base Fresh U P New Own)as NewReplay.
destruct(Yg2C start s mid 0 bo arr idx M Base Fresh U P(N.le_0_l _)New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid 0 M Base Fresh U P(N.le_0_l _)New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&Sk&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pl).
assert(At:reached(Yi guestFn_process_withdrawals)s(match Yi guestFn_process_withdrawals with Seq _ q=>q|_=>Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfT(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached(Yi guestFn_process_withdrawals)s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(We:Yg1t suffix stop en bo arr idx w).
{ apply(Yg2A suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)0 D Out(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop).
apply N.le_0_l. }
destruct(YaD withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Before:w2n cell+8<=w2n(w_bs w))by(now rewrite<-Eq).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(WordBefore:w2n cell+8<=w2n bs)by(rewrite Eq;exact Before).
destruct(YeG1 start s mid 0 bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P(N.le_0_l _)New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName WordBefore SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yar _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd.
assert(MidIndex:YEh mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDl mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1z b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y45 bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(Complete:Yg1z en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2N bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)0 D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop(N.le_0_l _)). }
assert(MergeSite:reached(Yi guestFn_process_withdrawals)s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(MergeKey:FLOOKUP(globals en)YbC=Some(ValWord keybuf))by(rewrite(YeCr s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6b en w suffix stop Source)as(pins&Offsets&Pin).
destruct(Yg2o input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite)as(nib&Nib&Nib0).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Nib0).
pose proof(Yg3p input ctxt s0 k s _ b bo arr idx w D(Yn _ _ _ _ _ _ Out Site)BodyLoop Wb)as LogBound.
assert(Replay:YiX start en).
{ refine(Yg3o input ctxt s0 k out s bo arr idx w rows(w2n n)pl rows n(BuilderKeyBuffer keybuf)D Out Site LogBound Order Rlow _ Nlim U P b en 0 BodyLoop(conj Wb Group)Rw _ Nw(N.le_0_l _)Loop(Ytv start mid b eq_refl NewReplay)).
- now rewrite<-Eq.
- unfold b;apply YaS. }
assert(KeyLower:w2n(w_bs w)+80<=w2n(YE(w_bs w))).
{ destruct(Y9a en bo arr idx w(proj1 We) (YNP input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(_&K&_);exact K. }
pose proof(Yg3a input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nib directory floor
D(Yn _ _ _ _ _ _ Out Site)MergeSite(proj1 We)MergeKey ArrB Align Fit Front Before Nib ltac:(lia)Offsets U P Merge(proj1(proj2(proj1 Complete)))Pin(proj2 Complete)ltac:(lia)ltac:(lia)ltac:(lia)Replay)as After.
eapply(Ytv start x);[reflexivity|].
exact(Ytv start fin x(YjL _ _ _ _ Done)After).
Qed.
End QbPM.
Module QbPN.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qagt Qagr Qb2 QG QN QT QJ Qaf Qao SiteTracker Qab QQ Qch Qc8 Qai Qcw QkR QaS QaP Qae QcG Qc4 Qeu Qax Qew Qac Qan Qc2 Qam Qav Qaj QbE Qix QfR Qau Qad Qc1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QanY QanX Qag Qne QaYI Qa7 QkR Qagu.
Local Abbreviation decode:=(Yi guestFn_decode_transaction).
Import QanZ Qanc Qah2 QcR Qana Qanb Qet QanQ QH2 Qand Qanl Qjv Qank QbI.
Local Abbreviation fresh:=(Yi guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(Yi guestFn_track_ancestor_access).
Import QU QaT Qdm Qq9 Qaai Qac.
Import extra.
Import finite_map.
Example withdrawal_unique_call:YeY(Qdm.invokes_name(strlit "process_withdrawals"))QG.entry_call=[Yi1].
Proof. vm_compute;reflexivity. Qed.
Theorem Yg3s {F}(start caller:state 64 F)site args body ls rt pl:code start=Yh ->reached QG.entry_call start site caller ->YN site(strlit "process_withdrawals")args ->entry_call caller(strlit "process_withdrawals")args body ls rt ->Ya caller(strlit "pl")pl ->site=Yi1/\args=[Var Local(strlit "pl")] /\body=Yi guestFn_process_withdrawals/\
Ya(set_locals ls(dec_clock caller))(strlit "pl")pl.
Proof.
intros C At Here Enter Pl.
assert(Hit:Qdm.invokes_name(strlit "process_withdrawals")site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as(-> & ->);reflexivity. }
pose proof(Yc4 _ _ _ _ _ C At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]].
change(strlit "process_withdrawals"=strlit "process_withdrawals" /\[Var Local(strlit "pl")]=args)in Here.
destruct Here as(_& <-). destruct Enter as(vs&Args&Found&Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
rewrite(YP _ _ C _ _ At)in Found.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yi guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Found)as(m&E&Arg& ->);injection E as<-.
exact(conj eq_refl(conj eq_refl(conj eq_refl Arg))).
Qed.
End QbPN.
Module Qvp.
Import QcR QmQ Qib Qdh Qd8 Qep Qaz QaD QkB Qq2 Qem Qae QaP.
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
Import QN QT Qaf QJ QU QQ QG Qai QaV Qda Qay Qav Qq9 QbT Qaa Qaj Qab Qac QRX.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QTq QeR QDP Qcq Qjw.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QtE Q0r QWh QbPM Qank Qjv.
Import QbPN QrW Qet Qb2 Qao SiteTracker.
Definition YVy f:=Yduf f&&negb(bool_decide(f=strlit "process_withdrawals")).
Theorem Yg3t input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YaV b ->
(forall s ws,lreach YaV b Yi1 s ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YiX start s ->YeaO s ws) ->YlF YaV b(YiX start)YVy ->YlF YaV b(YiX start)Yduf.
Proof.
intros D start U P Outer Supply Other site caller f args body ls rt Here Calls Mark Enter z v Body Own.
destruct(classical_dec(f=strlit "process_withdrawals"))as[->|Diff].
2:{ refine(Other site caller f args body ls rt Here Calls _ Enter z v Body Own);unfold YVy;rewrite Mark;destruct(bool_decide(f=strlit "process_withdrawals"))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Outer(Yac _ _ _ _ Here))as At.
assert(Is:site=Yi1).
{ assert(Hit:Qdm.invokes_name(strlit "process_withdrawals")site=true)by(destruct site;cbn[YN]in Calls;try contradiction;destruct Calls as(-> & ->);reflexivity).
pose proof(QaT.Yc4 _ _ _ _ _(proj1 M)At Hit)as In;rewrite withdrawal_unique_call in In;destruct In as[<-|[]];reflexivity. }
subst site;pose proof(Ytv start(Yl caller)caller eq_refl Own)as Pre.
pose proof Pre as((upper&cell&lo&hi&base&row&Old&Layout) &_).
pose proof Layout as(_&_&_&_&_&Ws&_).
destruct(Supply caller cell Here Ws Pre)as(bo&arr&idx&pl&rows&n&bs&Journal& (Pl&Fields) &Index&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
destruct(Yg3s start caller Yi1 args body ls rt pl(proj1 M)At Calls Enter Pl)as(_&Args& -> &Arg).
destruct(YSy YeaN Yi1 start caller 0 withdrawal_after_block_record M(Yae _ _ _ D)U P At(N.le_0_l _))as(b0&out&_&Out&_&CallSite).
set(en:=set_locals ls(dec_clock caller)).
pose proof(YbN _ _ _ _ _ _ _ _ _ CallSite Calls Enter)as Visit.
assert(Input:QeR.withdrawal_inputs en pl rows n bs)by(split;[exact Arg|exact Fields]).
assert(Same:Yl en=Yl caller)by(reflexivity).
pose proof(Yuc caller en hp directory parts records zones Same Dir)as E.
assert(Older:older_words caller en hp)by(unfold older_words;intros a _ _;reflexivity).
assert(Header:88<=w2n bs/\w2n bs+80<=w2n hp).
{ pose proof Fields as(_&PlBase&PlEnd&_).
pose proof(proj1 Block)as(base1&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))base1 len R)as(_&_&Top).
lia. }
pose proof(YeCH caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr parts records zones(proj1 Dir)Index Views)as V.
pose proof(YeCG caller en hp hp bs(N.le_refl _)eq_refl eq_refl Older Header eq_refl
pl rows n bo arr(proj1 Dir) (proj1 E)eq_refl eq_refl Index)as I.
apply(Ytv start z(Yl z)eq_refl).
exact(Yg3r input ctxt s0 k out en z bo arr idx pl rows n bs v cell hp directory parts records zones keybuf floor
D Out Visit Journal Input U P Body Ws I E V Address Floor Buf KeyEnd Block Cell Buffer KeyReg(Ytv start caller en Same Pre)).
Qed.
End Qvp.
Module QbPO.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf SiteTracker QQ Qac Qb2 Qq9 Qdp Qdw Qex Qeq Qd0 Qcf Qbm Qaa Qah Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRI:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yi guestFn_process_unchecked_system_transaction).
Lemma Yg3u {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s Yi1 caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid Yi1 caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(YfF withdraw_name a s Yi1 caller[Var Local(strlit "pl")]Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Definition Yg3v {F} root(start s t:state 64 F):=exists en z v,reached root start sysbody en/\Yl en=Yl s/\
evaluate(sysbody,en)=(Some(panSem.Return v),z) /\Yl t=Yl z.
Lemma Yg3w {F} root(start s caller:state 64 F)args tail:let site:=Seq(panLang.Call(Some(None,None))YcRI args)tail in
code start=Yh ->reached root start site s ->lreach site s Yi1 caller ->exists t,evaluate(panLang.Call(Some(None,None))YcRI args,s)=(None,t) /\Yg3v root start s t/\ locals t=locals s/\reached root start tail t/\lreach tail t Yi1 caller.
Proof.
intros site C At Path.
destruct(Yg3u s caller(panLang.Call(Some(None,None))YcRI args)tail eq_refl Path)as(t&Run&Rest).
destruct(Yc5 s t None YcRI args Run)as(body&ls&rt&v&z&Enter&Eval&Exit&Loc).
assert(Fn:FLOOKUP Yh YcRI=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Found)as ->.
exists t;split;[exact Run|split].
- exists(set_locals ls(dec_clock s)),z,v;split;[|exact(conj eq_refl(conj Eval Exit))].
eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|apply called_run with(rt:=rt);exact Enter].
- split;[exact Loc|split;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|exact Rest]].
Qed.
End QbPO.
Module QbPP.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaf SiteTracker QQ Qac Qb2 Qq9 Qdp Qdw Qex Qeq Qd0 Qcf Qbm Qaa Qah Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation YcRI:= (strlit "process_unchecked_system_transaction").
Local Abbreviation sysbody:= (Yi guestFn_process_unchecked_system_transaction).
Import QcA QcD QbPO QaZ.
Theorem Yg3x {F}(start b caller:state 64 F):mapped start ->reached QG.entry_call start YaV b ->lreach YaV b Yi1 caller ->exists a h v,evaluate(Yj8,b)=(None,a) /\Yg3v QG.entry_call start b a/\locals a=locals b/\
reached QG.entry_call start YoZ a/\
reached QG.entry_call start Yjs h/\
memory h=memory a/\globals h=globals a/\memaddrs h=memaddrs a/\be h=be a/\
FLOOKUP(locals h)(strlit "pl")=FLOOKUP(locals a)(strlit "pl") /\
evaluate(Ygx,h)=(None,v) /\Yg3v QG.entry_call start h v/\locals v=locals h/\
reached QG.entry_call start YhQ v/\lreach YhQ v Yi1 caller.
Proof.
intros M Outer Path.
destruct(Yg3w QG.entry_call start b caller YkW YoZ(proj1 M)Outer Path)as(a&Beacon&First&L&At&Rest).
destruct history_prefix_shape as(Shape&_&Pure);rewrite Shape in Rest.
destruct(lreach_first _ _ _ _ Rest)as[(Bad&_)|(q&m&Edge&R)];[discriminate Bad|].
inversion Edge;subst.
lazymatch type of R with lreach _ ?st _ _=>set(u:=st)in*end.
destruct(Yg3u u caller YDp Yjs eq_refl R)as(h&Hash&Later).
assert(Cs:code u=Yh)by exact(YP _ _(proj1 M)_ _ At).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&Byte&_).
pose proof(Yf7 _(@Yhb F)_ Pure u h None Cs Hash)as MG.
assert(HAt:reached QG.entry_call start Yjs h).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite Shape;apply Yvh;exact Edge]|apply seq_right_run;exact Hash]. }
destruct(Yg3w QG.entry_call start h caller YcvT YhQ(proj1 M)HAt Later)as(v&History&Second&Lv&Last&Visit).
exists a,h,v;split;[exact Beacon|];refine(conj First(conj L(conj At(conj HAt(conj(f_equal fst MG)(conj(f_equal snd MG)(conj D(conj Byte(conj _(conj History(conj Second(conj Lv(conj Last Visit))))))))))))).
rewrite(YeJ(strlit "pl")(YDp,u)eq_refl _ _ Hash(or_introl eq_refl));unfold u;cbn[set_var set_locals locals];try reflexivity;try now rewrite FLOOKUP_UPDATE.
Qed.
End QbPP.
Module QbPQ.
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
Import Qca QWh QeR Qq9 Qmr QbW Qam QcA QY Qae QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeC Qcq Qd7 QaS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QvV Qeq Qd0 SiteTracker Qao.
Local Abbreviation withdraw_name:= (strlit "process_withdrawals").
Local Abbreviation operand:= ([Var Local(strlit "pl")]).
Lemma Yg3y {F}(s caller:state 64 F)a q:allcalls withdraw_name a=[] ->lreach(Seq a q)s Yi1 caller ->exists mid,evaluate(a,s)=(None,mid) /\lreach q mid Yi1 caller.
Proof.
intros No R;destruct(lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|Done]];[discriminate Bad| |exact Done].
pose proof(YfF withdraw_name a s Yi1 caller operand Left(conj eq_refl eq_refl))as I;rewrite No in I;contradiction.
Qed.
Lemma Yg3z {F}(s caller:state 64 F)bo arr pl rows n bs cell:mapped s ->lreach Yfu s Yi1 caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeaO caller cell.
Proof.
intros M R Pl State;set(wsite:=Seq Yi1(Seq panLang.Skip request_site)).
destruct(Yg3y s caller YNq(Seq panLang.Skip wsite)eq_refl R)as(u&Run&Rest).
destruct(Yg3y u caller panLang.Skip wsite eq_refl Rest)as(v&Sk&Last);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(lreach_seq _ _ _ _ _ Last)as[(Bad&_)|[Left|(post&Do&Right)]];[discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& <-)|(q&m&Edge&_)];[|inversion Edge].
apply(YeaP caller bo arr pl rows n bs cell).
+exact(eq_trans(YeJ(strlit "pl")(YNq,s)eq_refl _ _ Run(or_introl eq_refl))Pl).
+exact(YeaQ s caller bo arr pl rows n bs cell M Run State).
- pose proof(YfF withdraw_name _ _ _ _ operand Right(conj eq_refl eq_refl))as Bad.
change(List.In(operand:list(exp 64)) [])in Bad;contradiction.
Qed.
Theorem Yg40 {F}(start entry caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start(Seq Yek Yfu)entry ->lreach(Seq Yek Yfu)entry Yi1 caller ->Ya entry(strlit "pl")pl ->YbR entry bo arr pl rows n bs cell ->YeaO caller cell.
Proof.
intros M Base U P Tx Path R Pl Catalog.
destruct(Yg3y entry caller Yek Yfu eq_refl R)as(fin&Run&Tail).
assert(Loop:reached QG.entry_call start Yek entry)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(End:reached QG.entry_call start Yfu fin)by(eapply reached_child;[exact Path|apply seq_right_run;exact Run]).
apply(Yg3z fin caller bo arr pl rows n bs cell(path_mapped _ _ _ _ M End)Tail).
- exact(eq_trans(YeJ(strlit "pl")(Yek,entry)eq_refl _ _ Run(or_introl eq_refl))Pl).
- refine(YeCU start entry fin 0 bo arr pl rows n bs cell M Base U P _ Loop Run(N.le_0_l _)Catalog).
intros x z val Site Do _;exact(Tx x z val Site Do).
Qed.
End QbPQ.
Module QbPR.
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
Import Qca Qq2 QWh QeR QvV Qq9 Qmr QbW Qam QcA QY Qae QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaM Qai QaV QeC Qcq Qd7 QaS Qud Qep Qdh Qq7 Qac QPH Qbm Qay Qda Qbj Qdp Qex Qdw Qc2.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QbPQ QD3 Qeq SiteTracker.
Theorem Yg41 {F}(start s caller:state 64 F)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall en last v,reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->YbR en bo arr pl rows n bs cell ->YbR last bo arr pl rows n bs cell) ->reached QG.entry_call start YhQ s ->lreach YhQ s Yi1 caller ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YeaO caller cell.
Proof.
intros M B U P Tx At R Payload Catalog.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg3y s caller panLang.Skip _ eq_refl R)as(u&SkipRun&Ru).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
assert(Root1:reached QG.entry_call start(Seq Qc2.fresh_tx_call(Seq Ys8 Yzw))s)by(eapply reached_child;[exact At|apply seq_right_run;reflexivity]).
destruct(Yg3y s caller Qc2.fresh_tx_call(Seq Ys8 Yzw)eq_refl Ru)as(v&Fresh&Rv).
assert(Root2:reached QG.entry_call start(Seq Ys8 Yzw)v)by(eapply reached_child;[exact Root1|apply seq_right_run;exact Fresh]).
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(YeCV start s v 0 bo arr pl rows n bs cell M B U P(N.le_0_l _)FreshAt Fresh Catalog)as PostFresh.
destruct(Yg3y v caller Ys8 Yzw eq_refl Rv)as(t&Anc&Rt).
assert(Root:reached QG.entry_call start Yzw t)by(eapply reached_child;[exact Root2|apply seq_right_run;exact Anc]).
pose proof(path_mapped _ _ _ _ M Root)as Mt.
pose proof(YeaR v t bo arr pl rows n bs cell(path_mapped _ _ _ _ M Root2)Anc PostFresh)as Ct.
assert(Plt:Ya t(strlit "pl")pl).
{ unfold Ya in*.
pose proof(YeJ(strlit "pl")(Ys8,v)eq_refl _ _ Anc(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "pl")(Qc2.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))as K2.
exact(eq_trans K1(eq_trans K2 Payload)). }
destruct(lreach_first _ _ _ _ Rt)as[(Bad&_)|(q&m&E&Next)];[discriminate Bad|].
change Yzw with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yek Yfu)))in E.
inversion E;subst.
destruct(lreach_first _ _ _ _ Next)as[(Bad&_)|(q&m&E2&Next2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next2 with lreach _ ?st _ _=>set(entry:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yek Yfu)entry)by(eapply reached_child;[eapply reached_child;[exact Root|apply Yvh;exact E]|apply Yvh;exact E2]).
assert(Loop:reached QG.entry_call start Yek entry)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(PlEntry:Ya entry(strlit "pl")pl)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Plt).
pose proof(YyU t entry bo arr pl rows n bs cell Mt eq_refl Ct)as State.
exact(Yg40 start entry caller bo arr pl rows n bs cell M B U P Tx LoopAt Next2 PlEntry State).
Qed.
End QbPR.
Module QbPS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Theorem Yg42 input ctxt s0 k b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YeHE input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YfH start b b'(proj1 M)At At')as<-.
destruct(Ydv5 input ctxt s0 k sys 0 D Sys(N.le_0_l _)U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfH start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmG input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyU first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QbPS.
Module QbPT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Import QWh QbPO QbPP QbPR QbPS SiteTracker Qq9 Qex Qdp Qag Qne QbW Qcq QaS.
Import Qam Qax Qae.
Theorem Yg43 input ctxt s0 k b caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->lreach YaV b Yi1 caller ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall bo arr pl rows n bs cell t,evaluate(Yj8,b)=(None,t) ->Yg3v YaV b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjs s ->evaluate(Ygx,s)=(None,t) ->Yg3v QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) ->
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yai s ->evaluate(Yai,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) ->forall cell,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord cell) ->YeaO caller cell.
Proof.
intros D start Outer Path U P Beacon History Tx cell Ws.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Outer)as Mb.
destruct(Yg3x start b caller M Outer Path)as(a&h&v&RunBeacon& (first&end1&rv&First&Frame1&Run1&Exit1) &L1&At&HAt&Mem&Gl&Dom&Byte&Pl0&RunHistory& (second&end2&ret&Second&Frame2&Run2&Exit2) &L2&Last&Visit).
destruct(Yg3w YaV b b caller YkW YoZ(proj1 Mb)(reached_root _ _)Path)as(a' &LocalRun&Returned&_).
change(evaluate(Yj8,b)=(None,a'))in LocalRun.
rewrite RunBeacon in LocalRun;injection LocalRun as<-.
pose proof Returned as(f&z&r&LocalFirst&_).
destruct(Yg42 input ctxt s0 k b f D Outer LocalFirst U P)as(bo&arr&pl&rows&n&bs&ws&Wb&Pl&Front&Before&Cb).
assert(Stable:keeps_key(strlit "ws")Ynm YaV=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mb)Stable(Yac _ _ _ _ Path))),Wb in Ws;injection Ws as<-.
pose proof(Beacon bo arr pl rows n bs ws a RunBeacon Returned Wb Pl Before Cb)as Ca.
pose proof Ca as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h0&key&log&owner&tab&Ha&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yo in H,Ha;rewrite H in Ha,Alloc;injection Alloc as<-.
assert(Ch:YbR h bo arr pl rows n bs ws).
{ apply(YeCS a h bo arr pl rows n bs ws hp hp(path_mapped _ _ _ _ M At)H
ltac:(unfold Yo;now rewrite Gl) (conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros x _ _;now rewrite Mem.
- intros;now rewrite Gl.
- exact Ca. }
pose proof(History bo arr pl rows n bs ws h v HAt RunHistory(ex_intro _ second(ex_intro _ end2(ex_intro _ ret(conj Second(conj Frame2(conj Run2 Exit2))))))Wb Pl Before Ch)as Cv.
apply(Yg41 start v caller bo arr pl rows n bs ws M(Yae _ _ _ D)U P(fun s t rv X Y=>Tx bo arr pl rows n bs ws s t rv X Y Wb Pl Before)Last Visit).
- unfold Ya in*;now rewrite L2,Pl0,L1.
- exact Cv.
Qed.
End QbPT.
Module QwX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qafo Qafp QQx Qak QcX QdS QaP Qago Qagp Qagq QtI QaN QmO Qafq Qagr Qags Qagn QafJ QPl Qagx Qagy Qfj Qew Qet QbNy Q7H Qaz QbNz QbOZ Qc8 QWi Qq9 Qai Qaq Qasc QasR QDP QbOa QbT QBL QbOY Qcz Qan Qd0 QdX QiA QY QgG Qex Qdp Qvp QbPT QbPS QWh QbPO Qdw Qag Qne Qcq Qgo Qa7 Qc9 Qjv QrW Qca Qam.
Definition Yg44 {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell t,evaluate(Yj8,b)=(None,t) ->Yg3v YaV b b t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR b bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yjs s ->evaluate(Ygx,s)=(None,t) ->Yg3v QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yai s ->evaluate(Yai,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell).
Definition Yg45 {F}(start:state 64 F):=forall b u,reached QG.entry_call start YaV b ->lreach YaV b Yi1 u ->exists cell,FLOOKUP(globals u)(strlit "ws")=Some(ValWord cell) /\YeaO u cell.
Theorem Yg46 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
(forall b,reached QG.entry_call start YaV b ->Yg44 start b) ->Yg45 start.
Proof.
intros D start U P History b u Outer Path.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YP _ _ C _ _ Outer)as Cb.
destruct(Yg3w YaV b b u YkW YoZ Cb(reached_root _ _)Path)as(a&LocalRun& (f&z&r&First&_) &_).
destruct(Yg42 input ctxt s0 k b f D Outer First U P)as(bo&arr&pl&rows&n&bs&ws&Wb&_).
assert(Wu:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _ Cb(eq_refl:keeps_key(strlit "ws")Ynm YaV=true)(Yac _ _ _ _ Path)));exact Wb. }
destruct(History b Outer)as[Beacon[Hist Tx]];exists ws;split;[exact Wu|].
exact(Yg43 input ctxt s0 k b u D Outer Path U P Beacon Hist Tx ws Wu).
Qed.
Theorem Yg47 input ctxt s0 k b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YaV b ->Yg45 start ->YlF YaV b(YiX start)YVy ->YlF YaV b(YiX start)Yduf.
Proof.
intros D start U P Outer Cats Other;apply(Yg3t input ctxt s0 k b D U P Outer);[|exact Other].
intros u ws Path Name _;destruct(Cats b u Outer Path)as(cell&Name' &Cat);rewrite Name in Name';now injection Name' as<-.
Qed.
End QwX.
Module QbPU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qkx QqJ QRZ Qk9 QhN Qfq Qb47 QEL QWe QMT QoF QoG QkP.
Import FrameIterationWork QbZ QiR Qh5 Qqy Qgq Qd5 QEh QeU QjV.
Lemma Yg48 {F}(origin s:state 64 F)ev rec site f args cost:YrO f=Some cost ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YN site f args ->forall p ls rt r z,YQi origin s ev rec/\Yd1 origin s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->YQi origin z ev rec/\Yd1 origin z ev rec.
Proof.
intros Price M Fr Gap Here p ls rt r z(Live&Watch)Entry Body Good.
split;[exact(Yesm origin site s ev rec f args cost Price M Fr Here p ls rt r z Live Entry Body Good)|].
intros a(Observe&Other);rewrite<-(Watch a(conj Observe Other)).
pose proof(proj1(proj1 Live))as Ev.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(Y72 ev rec a Gap Observe)as Away.
pose proof Entry as(vs&Args&Look&_);set(en:=set_locals ls(dec_clock s))in*.
unfold YrO in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)QEh.YFi Look)as ->.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+destruct(YCC en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEH en z ev sp v Ev Read Body)as(_&_&Cells).
exact(Cells a(YSY ev a 16 Away Roof ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YO4 en z tag ex(proj1 M)Body)).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(proj2(YwL en z ev v(proj1 M)Ev ltac:(lia)Body)).
unfold YaxR in Away;lia.
Qed.
End QbPU.
Module Q8I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qkx QqJ QRZ Qk9 QhN Qfq Qb47 QEL QWe QMT QoF QoG QkP.
Import QiR Qd5 QEh QeU QjV.
Import QbPU Qj2 Qgq Qh5 Qqy Qrk Qb0 QVI Qqn Qby Qwk FrameIterationWork QcW QbZ QCq QC5 Qbx.
Lemma Yg49 {F}(s:state 64 F)ev rec f args cost p ls rt r z:YrO f=Some cost ->mapped s ->YH ev ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->Yuw s ev rec ->Yuw z ev rec.
Proof.
intros Price M Fr Ev Entry Run Good Bank;pose proof Entry as(vs&Args&Look&_).
set(en:=set_locals ls(dec_clock s))in*;unfold YrO in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)QEh.YFi Look)as ->.
exact(Ye1A en z ev rec r M Ev Fr Run Good Bank).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(YwL en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct Bank as(base&cap&top&B&C&T&Geo);exists base,cap,top;rewrite !Keep,G by lia;auto.
Qed.
Lemma Yg4A {F}(s t:state 64 F)ev rec(b:word 8):mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Ybj s ev 16<Yt1(w2w b) ->eval s Yaq=Some(ValWord(w2w b)) ->evaluate(YA,s)=(None,t) ->YdA s t ev rec.
Proof.
intros M Fr Gap(St&Bank&Record)Short Fetch Run;apply(Y5x s t ev rec _ Fetch M Fr Gap);[|exact Run].
intros z r Step Flow;set(en:=YaZ s(w2w b))in*.
set(P:=fun x:state 64 F=>(YQi s x ev rec/\Yd1 s x ev rec) /\Yuw x ev rec).
assert(Data:forall x y,Yy y=Yy x ->P x ->P y).
{ intros x y Eq((Live&Watch) &B);split;[split;[exact(Ye3d s x y ev rec Eq Live)|]|exact(Ydh9 x y ev rec Eq B)].
intros a A;rewrite(f_equal fst Eq:memory y=memory x);exact(Watch a A). }
assert(Initial:P en)by(exact(conj(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl))Bank)).
assert(Body:P z).
{ refine(Yesl ev rec P(fun x H=>proj1(proj1(proj1 H)))Data _ en z(w2w b)r Short eq_refl M Fr Initial Step Flow).
intros site x f args cost Price Mx Fx Here p ls rt o last(Live&B)Entry Call Good;split.
- exact(Yg48 s x ev rec site f args cost Price Mx Fx Gap Here p ls rt o last Live Entry Call Good).
- exact(Yg49 x ev rec f args cost p ls rt o last Price Mx Fx(proj1(proj1(proj1 Live)))Entry Call Good B). }
destruct Body as(((Live&_) &Watch) &B);split;[split;[exact Live|split;[exact B|]]|exact Watch].
destruct Record as(e&c&E&C&Fe&Low&G&Old).
unfold YF in E;rewrite(proj1 St)in E;injection E as<-;rewrite(proj1(proj2 St))in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Live)|split;[exact(proj1(proj2 Live))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(W:forall i,i<64 ->i<>32 ->Yj z rec i=Yj s rec i).
{ intros i Bound Diff;apply Watch;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia]. }
unfold Yaa;change(theWord(memory z(rec+n2w 48)%w))with(theWord(Yj z rec 48));change(theWord(memory z(rec+n2w 56)%w))with(theWord(Yj z rec 56));rewrite !W by lia;exact Old.
Qed.
End Q8I.
Module QAa.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkF QKv QxD QVv QVi QC5 QCq QdF QmL QG Qai Qw7 Qaj Qav QQ QT QN.
Open Scope N_scope.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Definition Yg4B {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\Yrz s b.
Lemma Yg4C {F}(s t:state 64 F)ev rec j:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->
~YbP s t j ->Y8 s ->Yg4B s ->YdA s t ev rec.
Proof.
intros M Fr Gap L Run Work NC _(pc&b&Pc&Fetch&child&Active&Short).
unfold YF in Active;rewrite(proj1(proj1 L))in Active;injection Active as<-.
destruct(YmY s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yg4A(Ybk(Ya0 s)pc)u ev rec b M Fr Gap L Short Fetch Call)as Seen.
exact(Yrp s u t ev rec(f_equal(@Yy _)End)Seen).
Qed.
Definition Yq2 {F}(s t:state 64 F)j:=YfVY s t j/\
(YbP s t j \/ ~Yg4B s).
End QAa.
Module Qn4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZs Qe2 QX5 Q0c QXw QcR QdF Qap QAa QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai QaK Qdj QbX Qah Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Open Scope N_scope.
Definition Yg4D {F}(en:state 64 F)msg addr:=forall te count,Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached YaY en Yct entry ->forall site s f args b ls rt,reached Yct entry site s ->YN site f args ->YbpC f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
End Qn4.
Module QbPV.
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
Import QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qcx Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF.
Open Scope N_scope.
Import Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8.
Import asm.
Import extra.
Import Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY.
Import QbCa QbCe QbCd Qa8t QyR QdN QeF Qei QeU Qbn QaU QbCN QJb Qce Qbu QEh Qam Qa2 ProtectedGlobal Qi6 QkP Qao QoF QdZ Qo3 QQd QNC Qah.
Import QC2 Qfc QeD QB2 Qyk Qaw Qa8 QbCl QbCb Qac Qil QaB Qay Qje Qdf QbU.
Lemma Yg4E {F} root(start origin s t:state 64 F)ev rec key q rv:let node:=DecCall key quad(strlit "stack_pop")[]q in
mapped start ->YH ev ->w2n rec+104<=w2n ev ->reached root start node s ->Yjb origin s ev rec ->evaluate(node,s)=(Some(panSem.Return rv),t) ->exists x z,reached root start q x/\Yjb origin x ev rec/\spendable x ev=spendable s ev/\
evaluate(q,x)=(Some(panSem.Return rv),z) /\Yl t=Yl z.
Proof.
intros node M Fr Gap At Live E.
destruct(YeS root start s t _ _ _ _ _ rv At E)as(vs&p&ls&rt&val&mid&last&A&Look&_&Run&Visit&Tail&End&_).
assert(Enter:QJ.entry_call s(strlit "stack_pop")[]p ls rt)by(exists vs;split;[exact A|split;[exact Look|exact(Yao3 _ _ _ _ _ _ _ _ E)]]).
assert(Here:YN node(strlit "stack_pop")[])by exact(conj eq_refl eq_refl).
pose proof(YfOE root start origin ev rec node(strlit "stack_pop")[]M Fr Gap eq_refl Here s p ls rt _ mid At Live Enter Run I)as B.
pose proof(YfLp root start ev rec(spendable s ev)M Fr node(strlit "stack_pop")[]eq_refl Here s p ls rt _ mid At(conj(proj1(proj1(proj1 Live)))eq_refl)Enter Run I)as(_&Bal).
exists(set_var key val(set_locals(locals s)mid)),last;split;[exact Visit|split;[exact(YCx origin mid _ ev rec eq_refl B)|split;[exact Bal|exact(conj Tail End)]]].
Qed.
Definition Yg4F f:=Ydx(map strlit["stack_pop";"pc_add"])f.
Import QbCp.
Lemma Yg4G wide:Yj9(YfOQ wide)Yg4F(YfOT wide)=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QPT.
Lemma Yg4H {F} wide(origin s x t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfO6 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached(YfOP wide)s(YfOT wide)x ->Yjb origin x ev rec ->evaluate((YfOT wide),x)=(Some(panSem.Return rv),t) ->spendable t ev=spendable x ev.
Proof.
intros M Fr Gap Ev Len Gas Bound Align Roof At Live E.
set(P:=fun y:state 64 F=>Yjb origin y ev rec/\spendable y ev=spendable x ev).
assert(T:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D _ _(B&A);split;[exact(YCx origin u v ev rec D B)|].
unfold spendable,Qa8.Ybj,Yj;rewrite(f_equal fst D:memory v=memory u);exact A. }
assert(Helpers:forall site f args,Yg4F f=true ->YN site f args ->YcF(YfOP wide)s P site f args).
{ intros site f args H Here u p ls rt r z Hit(B&Bal)Enter Run Good.
assert(S:YfOC f=true)by(apply Ymj in H;destruct H as[<-|[<-|[]]];reflexivity).
assert(N:Yzi f=true)by(apply Ymj in H;destruct H as[<-|[<-|[]]];reflexivity).
split;[exact(YfOE(YfOP wide)s origin ev rec site f args M Fr Gap S Here u p ls rt r z Hit B Enter Run Good)|].
exact(proj2(YfLp(YfOP wide)s ev rec(spendable x ev)M Fr site f args N Here u p ls rt r z Hit(conj(proj1(proj1(proj1 B)))Bal)Enter Run Good)). }
assert(W:forall q,(YfOQ wide)q=true ->Yd0(YfOP wide)s P q).
{ intros q Mark u r v Hit(B&Bal)Step Good.
destruct(YfOX wide origin s ev rec cur gas M Fr Gap Ev Len Gas Bound Align Roof q Mark u r v Hit B Step Good)as(K&G).
exact(conj K(eq_trans G Bal)). }
exact(proj2(YAp(YfOP wide)s P T Yg4F Helpers M(YfOQ wide)W(YfOT wide) (Yg4G wide)x _ t At(conj Live eq_refl)E I)).
Qed.
Import Qb1C.
Local Opaque evaluate Yh guestAst.
Lemma Yg4I {F}(s:state 64 F) (base:word 64)args p ls rt:mapped s ->QJ.entry_call s(strlit "charge_with_memory")(panLang.Const base::args)p ls rt ->FLOOKUP ls(strlit "base")=Some(ValWord base).
Proof.
intros M Enter.
apply(YeiR s(strlit "charge_with_memory")(panLang.Const base)args(strlit "base")base[(strlit "start",quad);(strlit "size",quad)]One(Yi guestFn_charge_with_memory)One p ls rt(proj1 M)eq_refl eq_refl ltac:(vm_compute;reflexivity)Enter).
Qed.
Theorem Yg4J {F} wide(s t:state 64 F)ev rec cur gas rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjb s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfO6 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate((YfOP wide),s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Gap Live Len Gas Fund Align Roof E.
pose proof E as FirstRun;rewrite YfOW in FirstRun.
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
destruct(Yg4E(YfOP wide)s s s t ev rec(strlit "start")(YfOV wide)rv M Fr Gap
ltac:(rewrite<-YfOW;apply reached_root)Live FirstRun)as(x&z&At1&L1&Bal1&End1&Z1).
destruct(Yg4E(YfOP wide)s s x z ev rec(strlit "value")(YfOU wide)rv M Fr Gap
At1 L1 End1)as(y&u&At2&L2&Bal2&End2&Z2).
unfold YfOU in End2,At2.
destruct(YaD(YfOS wide) (YfOT wide)y u rv eq_refl End2)as(after&Charge&End).
assert(Visit:reached(YfOP wide)s(YfOT wide)after)by(eapply reached_child;[exact At2|apply seq_right_run;exact Charge]).
unfold YfOS in Charge.
destruct(YbE _ _ _ _ _ Charge I)as(vs&pc&ls&rt&val&mid&A&Look&Exec&_& ->).
lazymatch type of Charge with evaluate(panLang.Call _ _ ?args,_) =_=>set(argv:=args)in*end.
assert(Enter:QJ.entry_call y(strlit "charge_with_memory")argv pc ls rt)by(exists vs;split;[exact A|split;[exact Look|eapply YetC;exact Charge]]).
pose proof(path_mapped _ _ _ _ M At2)as My.
pose proof(YfOB s y mid ev rec argv pc ls rt _ My Fr Gap L2 Enter Exec I)as B3.
pose proof(Yg4H wide s s _ u ev rec cur gas rv M Fr Gap Ev Len Gas Fund Align Roof Visit(YCx s mid _ ev rec eq_refl B3)End)as Bal3.
destruct(YfN3 y argv pc ls rt My Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
assert(Three:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)))by(eapply Yg4I;[exact My|exact Enter]).
rewrite Three in Base;injection Base as<-.
destruct L2 as(B&Buf&Arena).
pose proof(proj1(YfMy(set_locals ls(dec_clock y))mid val ev rec(n2w 3)a b c d h i j k My Fr Buf(proj1(proj1 B))Arena Three Start Size Exec))as Pay.
change(spendable mid ev+3<=spendable y ev)in Pay.
change(spendable u ev=spendable mid ev)in Bal3.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite Z1,Z2;change(spendable u ev+3<=spendable s ev);lia.
Qed.
End QbPV.
Module QbPW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QNR QCx QxX Qkx QqJ QI8 Qtm Qj2 QbCO QtV Q51 QHL Qil QJb Qwk QbCW Qgd Quh QCS Qf9 QJ9 QbCj QbCf QNC QbK Qau Qsk QbPV QC2 Q35 QEN QbCp QPT.
Theorem Yg4K {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y5V wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjb s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->YfO6 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YrZ s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr Gap Live Len Gas Cap Al Limit(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=YaZ(Ybk(Ya0 s)pc)(w2w b))in Body.
assert(Route:exists cost,YfU(w2w b:word 64)dispatcher=Some(cost,Some(Ykj(YfOZ wide)))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;apply YfOa. }
destruct Route as(cost&R);destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfOb wide)as Fn.
destruct(YaT6 _ _ en z rv(proj1 M) (Yxg _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Yg4J wide(set_locals FEMPTY(dec_clock en))last ev rec cur gas v M Fr Gap Live Len Gas Cap Al Limit E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qa8.Ybj,Yj;rewrite Mem;exact Debit.
Qed.
Theorem Yg4L {F} wide(s t:state 64 F)(b:word 8)price ev rec cur gas:w2n b=Y5V wide ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjb s s ev rec ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YrZ s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof. intros;eapply(Yg4K wide s t b price ev rec cur gas);eauto;now left. Qed.
End QbPW.
Module QbPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QuG Q4h QAw Qkf QKF Qrv Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QCq QNC QbK QC5 Qlr QbPW QEN Qe7.
Theorem Yg4M wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YMq start ->YgJ start ->reached QG.entry_call start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YrZ(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbP(dec_clock s)t j ->YfVR wide(dec_clock s) ->Yzn d s=Some n ->exists depth,YcBr depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem Input.
pose proof(proj1 Mem)as Fetch.
destruct(YfG3 _ _(YfUi input ctxt s0 k D Banks Sites s At On Tick))as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(YgD start M0(Yae _ _ _ D)(YgE _(proj1 M0)Sites))as(U&P).
pose proof(Ymp start s Yb7 0 M0(Yae _ _ _ D)U P eq_refl At(N.le_0_l _))as Arena.
destruct(YfVU wide(dec_clock s)t ev rec j M Fr Gap Live Run Work NC Arena Mem)as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YEE(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
destruct Fetch as(addr&Pc0&B0).
set(byte:=(n2w(Y5V wide):word 8)).
assert(ByteCast:(w2w byte:word 64)=n2w(Y5V wide))by(destruct wide;reflexivity).
rewrite<-ByteCast in B0.
assert(Em:Ybh s)by exact(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y1q(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YBJ(dec_clock s)t j q(proj1 M)Run Work Event).
- pose proof Event as(pc&z&rv&Pc&Fetch&_).
assert(Byte:w2n b=w2n byte)by exact(Yi3(dec_clock s)pc addr b byte Pc Pc0 Fetch B0).
assert(ByteEq:w2n b=Y5V wide)by(destruct wide;exact Byte).
destruct(proj2 Mem ev Es)as(Buf0&Al&Checked).
destruct(YfVT wide(dec_clock s)ev rec Fr(proj1 Live)Buf0 Al Checked)as(cur&gas&Len&Gas&Cap&Align&Roof).
pose proof(Yg4K wide(dec_clock s)t b q ev rec cur gas ByteEq M Fr Gap(conj(conj Live(fun _ _=>eq_refl))(conj Buf0 Arena))Len Gas Cap Align Roof Event)as Debit.
unfold Y1q;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfUk(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfUn(Ybk(Ya0(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
pose proof(Yi3(dec_clock s)pc addr b byte Pc Pc0 Fetch B0)as Byte;assert(w2n byte<>253)by(destruct wide;discriminate);lia.
+unfold Y1q;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfVJ(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfVH(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
Theorem Yg4N wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YMq start ->YgJ start ->reached QG.entry_call start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YrZ(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbP(dec_clock s)t j ->Y8g wide(dec_clock s) ->Yzn d s=Some n ->exists depth,YcBr depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Mem.
exact(Yg4M wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC(YfVS wide(dec_clock s)Mem)).
Qed.
Theorem Yg4O wide input ctxt s0 k s t e d n j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YMq start ->YgJ start ->reached QG.entry_call start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YrZ(dec_clock s)t e ->source_work YI YU(dec_clock s)=Some j ->
~YbP(dec_clock s)t j ->YfVQ wide(dec_clock s) ->
(forall ev,YF s ev ->Yad s ev/\Ydw s ev) ->Yzn d s=Some n ->n<=200000001 ->exists depth,YcBr depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Work NC Fetch Placed Input Limit.
apply(Yg4N wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC);[|exact Input].
split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as[Buf Align].
exact(conj Buf(Ye4a s ev d n Active Align Input Limit)).
Qed.
End QbPX.
Module QbPY.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 Qjo QCo QCp Qba QFH QGK Qju Qyi QJ QQ QiD QP1 Qa62 QRE QBO QTP QbD QGW QMR QbV.
Definition Yg4P {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayV s) /\
(forall s t b,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->Yaxi b=true ->YayJ(dec_clock s)t b ->YayW(Yl s)) /\
(forall s t e n,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t e ->YayR e ->YeP s n ->n<=credit ->exists m,YeP t m/\m<n).
Lemma Yg4Q {F} root(start:state 64 F)credit:Yg4P root start credit ->Ye4c root start credit.
Proof.
intros(Basic&Rejected&Other)s t n Site M On Fuel Pot Bound Run Active.
destruct(QaE.YaL YI YU(dec_clock s))as(j&W).
destruct(YEE(dec_clock s)t j Run W)as[Clean|Live].
{ exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Clean Logic.I Pot Bound). }
destruct(YayK(dec_clock s)t j(proj1 M)Run W)as[Cleanup|[(b&k&Returned)|(b&k&h&Failed&Path)]].
- exact(Other s t(frame_cleanup j)n Site M On Fuel Run Active Cleanup Logic.I Pot Bound).
- destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|Rest].
+exact(YayH s t b k n(proj1 M)Known(YayY s Live(Basic s t b k Site M On Fuel Run Active Returned Known))Pot Returned).
+apply(Other s t(opcode_returned b k)n Site M On Fuel Run Active Returned);[split;[exact(Yaxk(dec_clock s)t b k Returned)|tauto]|exact Pot|exact Bound].
- destruct(Yaxi b)eqn:B.
+apply(YayQ(dec_clock s)t b n(proj1 M) (YayZ(Yl s)Live(Rejected s t b Site M On Fuel Run Active B Path))).
*exact(YL6 s(dec_clock s)n eq_refl eq_refl Pot).
*exact B.
*exact Path.
+exact(Other s t(opcode_failed b k h)n Site M On Fuel Run Active Failed B Pot Bound).
Qed.
End QbPY.
Module Qv5.
Import Base.
Import QgS.
Open Scope N_scope.
Import Qct.
Definition Yg4R:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.
Theorem Yg4S:YdhU YUF=Some Yg4R.
Proof. vm_compute;reflexivity. Qed.
End Qv5.
Module Q2E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QuG Q4h QAw Qkf QKF Qrv Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QCq QNC QbK QC5 Qlr QbPW QEN Qe7 QbPX QbPY Qv5 QgS QmX.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 Qjo QCo QCp Qba QFH QGK Qju Qyi QJ QQ QiD QP1 Qa62 QRE QBO QTP QbD QGW QMR QbV.
Definition Yg4T {F}(s t:state 64 F):=exists wide j,source_work YI YU(dec_clock s)=Some j/\~YbP(dec_clock s)t j/\
YfVQ wide(dec_clock s) /\forall ev,YF s ev ->Yad s ev/\Ydw s ev.
Definition Yg4U {F} root(start:state 64 F) (credit:N):=
(forall s t b k,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t(opcode_returned b k) ->(b=n2w 0 \/b=n2w 91) ->YayV s) /\
(forall s t b,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->Yaxi b=true ->YayJ(dec_clock s)t b ->YayW(Yl s)) /\
(forall s t e n,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t e ->YayR e ->YeP s n ->n<=credit ->~Yg4T s t ->exists m,YeP t m/\m<n).
End Q2E.
Module QbPZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QPT Qgu QN QT QnY Qo5 QhI Qe3 Q35 QbCp QQ Qat FrameIterationWork QaJ QbZ Qeh QbPW QEN Qbk QJ9 QTR Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qgd Qsk Quh QaF QZ QC5 Q2E Qby Qcx Qa8 QP1 Q3p QarH.
Definition Yg4V {F} (s:state 64 F)(b:word 8):=exists ev wide a c d h,YF s ev/\w2n b=Y5V wide/\
fst(evaluate(Yi guestFn_stack_pop,Yl s))=Some(panSem.Return(Yi2 a c d h)) /\
w2n(Yaa(memory s)ev 32)<w2n(Yhk a c d h)+(if wide then 32 else 1) /\ wide=true/\ dimword 64+w2n(Yaa(memory s)ev 40)<w2n(Yhk a c d h)+32.
Import QJ QiD QBO Qeh QaK Qaa Qba FrameIterationWork.
End QbPZ.
Module QbPa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QuG Q4h QAw Qkf QKF Qrv Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QCq QNC QbK QC5 Qlr QbPW QEN Qe7 QbPX QbPY Qv5 QgS QmX.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 Qjo QCo QCp Qba QFH QGK Qju Qyi QJ QQ QiD QP1 Qa62 QRE QBO QTP QbD QGW QMR QbV Qby Q2E Qlr QC5 QY.
Definition Yg4W {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t e ->YayR e ->YeP s n ->200000001<n<=credit ->Yg4T s t ->
(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615) ->exists m,YeP t m/\m<n.
Theorem Yg4X input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YMq start ->YgJ start ->Yg4U QG.entry_call start credit ->Yg4W QG.entry_call start credit ->Yg4P QG.entry_call start credit.
Proof.
intros D start Banks Sites(Basic&Rejected&Other)Saturated;split;[exact Basic|split;[exact Rejected|]].
intros s t e n At M On Tick Run End Event Case Pot Bound.
destruct(classic(Yg4T s t))as[Aligned|Miss];[|exact(Other s t e n At M On Tick Run End Event Case Pot Bound Miss)].
destruct(proj1(YYA s n)Pot)as(d&Read).
pose proof Aligned as(wide&j&Work&NC&Fetch&Placed).
destruct(classic(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615))as[Full|Room].
- destruct(N.le_gt_cases n 200000001)as[Low|High].
+destruct(Yg4O wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Fetch Placed Read Low)as(depth&Check).
unfold YcBr in Check;destruct(Yzn depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply YYA;exists depth;exact Next|now apply N.ltb_lt].
+exact(Saturated s t e n At M On Tick Run End Event Case Pot(conj High Bound)Aligned Full).
- assert(Ready:Y8g wide(dec_clock s)).
{ split;[exact Fetch|];intros ev Active;destruct(Placed ev Active)as(Buf&len&Len&Align);split;[exact Buf|].
unfold YKC;apply andb_true_iff;split.
- apply N.eqb_eq;unfold Yaa,Yj in*;change(w2n(theWord(memory s(ev+n2w 32)%w))mod 32=0);now rewrite Len.
- apply N.ltb_lt;change(w2n(Yaa(memory s)ev 64)<18446744073709551615).
assert(NotFull:w2n(Yaa(memory s)ev 64)<>18446744073709551615)by(intro Eq;apply Room;now exists ev).
pose proof(w2n_lt(Yaa(memory s)ev 64));change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yg4N wide input ctxt s0 k s t e d n j D Banks Sites At M On Tick Run Event Work NC Ready Read)as(depth&Check).
unfold YcBr in Check;destruct(Yzn depth t)as[m|]eqn:Next;[|discriminate].
exists m;split;[apply YYA;exists depth;exact Next|now apply N.ltb_lt].
Qed.
End QbPa.
Module QbPb.
Import QBh.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qcw QAP Qyu Q83 Qeh QAO Qjc Qa8 Qju QiD Qba FrameIterationWork QbV Qbl Qau Qaqe QbG QBl QQ Qaj Qav QJ Qaf Qaa QN QT QU QKF Qac Qcg Qbx Qa1 QbD QdZ QaK Qab QaJu QRE QqB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qch Qc8 QaFf Qb0 Qrk QJg Qqn QbO QaF Qce QY Qzh Qui QbDc QkF QLg Q2E.
Definition Yg4Y {F} root(start:state 64 F)credit:=forall s t e n,reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t e ->YOV e ->YO6 e=false ->YOM e=false ->YeP s n ->n<=credit ->~Yg4T s t ->exists m,YeP t m/\m<n.
Theorem Yg4Z input ctxt s0 k credit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YMq start ->YgJ start ->Yg4Y QG.entry_call start credit ->Yg4U QG.entry_call start credit.
Proof.
intros D start Banks Sites Other.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgD start M0(Yae _ _ _ D)(YgE _(proj1 M0)Sites))as(U&P).
assert(Fields:forall s,reached QG.entry_call start Yb7 s ->YlV s ->clock s<>0 ->Yaya s/\Ybt7 s/\Y8 s/\Ybh s).
{ intros s Hit On Tick.
destruct(YfUi input ctxt s0 k D Banks Sites s Hit On Tick)as(ev&rec&tail&root&stack&Live&Nest&Spill&_).
assert(Head:Ye1J s)by(exists ev,rec,tail,root,stack;auto).
pose proof(Ymp start s Yb7 0 M0(Yae _ _ _ D)U P eq_refl Hit(N.le_0_l _))as Arena.
split;[|split;[|split;[exact Arena|exact(Yez input ctxt s0 k QG.entry_call Yb7 s(strlit "evm_empty")D Hit(or_introl eq_refl))]]].
- intros child r older Ch;destruct(YcBq s child r older Ch)as(d&I);apply YcBh.
exact(proj1(Ye1K s d child r older Head I)).
- intros child r older Ch;destruct(YcBq s child r older Ch)as(d&I).
destruct Arena as(hp&fp&sp&Ptr&Ord);apply(YcBl s child r older hp fp sp Ptr Ord).
exact(proj2(proj2(Ye1K s d child r older Head I)hp fp sp Ptr)). }
split;[|split].
- intros s t b j Hit M On Tick _ _ _ _ ev rec tail Ch.
exact(Yayc ev rec tail(proj1(Fields s Hit On Tick)ev rec tail Ch)).
- intros s t b Hit M On Tick _ _ _ _.
destruct(Fields s Hit On Tick)as(Geo&_&_&Empty).
apply(Yayd(Yl s)M Empty).
intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Ysm(Yl s)s _ _ _ eq_refl Ch)).
- intros s t e n Hit M On Tick Run Active _ _ Pot Bound NoStore.
destruct(Fields s Hit On Tick)as(Geo&Ops&Arena&Empty).
refine(Ye1I s t n M Empty Geo(fun _ _ _=>Ops) (fun _ _ _=>conj Ops Arena)_ Run Pot).
intros event Step Need Push Imm Input;exact(Other s t event n Hit M On Tick Run Active Step Need Push Imm Input Bound NoStore).
Qed.
End QbPb.
Module QbPc.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QyF QaEv QaMo Qvu QaMn QaMu QaMq QaMl.
Local Opaque guestAst Yh evaluate.
Definition Yg4a(p:prog 64)f:=YcOM f||bool_decide(f=strlit "mpt_fail") ||bool_decide(p=YcO1).
Example decoder_writer_sites:site_writer_check YcOK(fun _ _=>false)Yg4a decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Theorem Yg4b input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->
(forall q u g xs body loc sh,reached b(set_locals ls(dec_clock s))q u ->YN q g xs ->List.In g YcOB ->QJ.entry_call u g xs body loc sh ->Ye0 body(set_locals loc(dec_clock u))addr) ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Floor Rlp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YbRE YcOK(fun _ _=>false)Yg4a decoder_body en addr decoder_writer_sites).
- intros q u g xs body loc sh Visit Call Class Entry;unfold Yg4a in Class;repeat rewrite Bool.orb_true_iff in Class.
destruct Class as[[Read|Fail]|Clear].
+unfold YcOM in Read;apply existsb_exists in Read as(name&In&Eq);apply bool_decide_spec in Eq;subst;exact(Rlp _ _ _ _ _ _ _ Visit Call In Entry).
+apply bool_decide_spec in Fail;subst g.
assert(Fn:FLOOKUP Yh(strlit "mpt_fail")=Some([(strlit "code",One)],(Yi guestFn_mpt_fail,One)))by(vm_compute;reflexivity).
pose proof Entry as(_vs&_&Lu&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ en C _ _ Visit)Fn Lu)as ->.
apply(YbRE(fun _ _=>false)(fun _ _=>false)(fun _ _=>false) (Yi guestFn_mpt_fail) (set_locals loc(dec_clock u))addr eq_refl);intros;discriminate.
+apply bool_decide_spec in Clear;subst q;destruct Call as[Name Args];change(strlit "memzero"=g)in Name;subst g;subst xs.
exact(YcOH start s u site args _ ls rt body loc sh addr M Base At Here Enter Visit Entry Floor).
- intros a e u dst v Visit Class Dest Val;unfold YcOK in Class;apply Bool.orb_true_iff in Class as[Fixed|Lane].
+apply existsb_exists in Fixed as(i&Inside&Eq);apply bool_decide_spec in Eq;subst a.
destruct(YcOY start s u site args _ ls rt i e v(proj1 M)
(YZG input ctxt s0 k D)At Here Enter Visit Val)as(w& ->).
exact(YcOI _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i Inside)Floor Dest).
+apply Bool.andb_true_iff in Lane as[Eq Scalar];apply bool_decide_spec in Eq;subst a.
destruct(Yae7 e u v Scalar Val)as(w& ->);split;[|exact Logic.I].
pose proof(YcP1 start s site args _ ls rt M Base At Here Enter e u dst Visit Dest);intro Eq;subst;lia.
- intros;discriminate.
Qed.
End QbPc.
Module QbPd.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QyF QaEv QaMo Qvu QaMn QaMu QaMq QaMl QcR QbPc Qci QjO QbU.
Local Opaque guestAst Yh evaluate.
Definition Yg4c:=Eval vm_compute in
List.filter Y0W(subs(Yi guestFn__rlp_validate_items_body)++subs(Yi guestFn_rlp_list_to_slices)).
Definition Yg4d(q:prog 64):=match q with|Store _ _=>negb(existsb(fun p=>bool_decide(p=q))Yg4c)
|StoreByte _ _=>true|_=>false end.
Definition Yg4e:=Eval vm_compute in grow_preparation 12 YcOB.
Definition Yg4f:=Ydx Yg4e.
Example rlp_writers_closed:forallb(YaG Yg4d Yg4f)(functions guestAst)=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.
Lemma Yg4g g:List.In g YcOB ->Yg4f g=true.
Proof. intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Definition Yg4h {F}(en:state 64 F)addr:=forall a e u dst v,List.In(Store a e)Yg4c ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v).
Theorem Yg4i input ctxt s0 k site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yg4h(set_locals ls(dec_clock s))addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Safe.
apply(Yg4b input ctxt s0 k site s args b ls rt addr D At Here Enter High).
intros q u g xs body loc sh Visit Call In Entry.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ start Cs _ _ At)as C.
pose proof Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C decoder_code L)as ->.
set(en:=set_locals ls(dec_clock s))in*;pose proof(YP _ en C _ _ Visit)as Cu.
pose proof(Yer _ _ rlp_writers_closed u g xs body loc sh Cu Entry(Yg4g g In))as Checked.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Call Entry)as AtBody.
split.
- intros a e st dst v Hit Dest Val.
pose proof(YaU _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit)as Listed.
cbn[Yg4d]in Listed;apply Bool.negb_false_iff in Listed;apply existsb_exists in Listed as(p&Ip&Eq).
apply bool_decide_spec in Eq;subst p;exact(Safe a e st dst v Ip(Yn _ _ _ _ _ _ AtBody Hit)Dest Val).
- intros a e st dst Hit;pose proof(YaU _ _ rlp_writers_closed _(set_locals loc(dec_clock u))_ _ Cu Checked Hit);discriminate.
Qed.
End QbPd.
Module QbPe.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QyF QaEv QaMo Qvu QaMn QaMu QaMq QaMl QcR QbPc Qci QjO QbU.
Local Opaque guestAst Yh evaluate.
Import QbPd Qbi QbE1 QJn QIP Qa0O QaL.
Definition push_locals:list(varname*shape):=[(strlit "after",One);(strlit "end",One);(strlit "top",One)].
Lemma Yg4j {F}(en:state 64 F)addr:code en=Yh ->YdMF push_locals en ->YdM8 en addr ->Ye0 Ya8Y en addr.
Proof.
intros C Loc Room;unfold Ya8Y.
apply(YfWa en _ _ _ _ push_locals[]24 addr C);try reflexivity.
- exact Loc.
- intros h I;contradiction.
- exact(scratch_room en(n2w 24)addr C Room).
Qed.
Definition Yg4k:=Eval vm_compute in List.filter Y0W(subs Ya8T).
Definition Yg4l(q:prog 64):=match q with Store a(Var Local k)=>match Yyo(strlit "rec")a with Some _=>Ydx(map strlit["after";"end";"top"])k|_=>false end|_=>false end.
Definition Yg4m(q:prog 64):=match q with DecCall k One f[Const n]_=>bool_decide(k=strlit "rec") &&bool_decide(f=strlit "scratch_alloc") && (w2n n=?24)|_=>false end.
Definition Yg4n:=Eval vm_compute in grow_preparation 12[strlit "decode_account_from_leaf"].
Definition Yg4o:=Ydx Yg4n.
Example parser_push_cut:forallb(cut_entry Yg4m Yg4l Yg4o)(functions guestAst)=true/\
Yfc Yg4m Yg4l Yg4o decoder_body=true.
Proof.
vm_compute;repeat match goal with|-context[excluded_middle_informative ?P] =>destruct(excluded_middle_informative P);try congruence end;auto.
Qed.
Import QaT.
Example push_bindings:YeY Yg4m decoder_body=[Ya8Y].
Proof. vm_compute;reflexivity. Qed.
Example marked_push_stores:forallb Yg4l Yg4k=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yg4p:=Eval vm_compute in List.filter Y0W(subs(Yi guestFn_rlp_list_to_slices)).
Example parser_store_partition:Yg4c=Yg4k++Yg4p.
Proof. reflexivity. Qed.
Theorem Yg4q {F}(en:state 64 F)addr:code en=Yh ->
(forall x,reached decoder_body en Ya8Y x ->YdMF push_locals x/\YdM8 x addr) ->
(forall a e u dst v,List.In(Store a e)Yg4p ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)) ->Yg4h en addr.
Proof.
intros C Push Slices a e u dst v Listed Visit Dest Value;rewrite parser_store_partition in Listed.
apply in_app_or in Listed as[Ip|Ip];[|exact(Slices _ _ _ _ _ Ip Visit Dest Value)].
assert(Bad:Yfc Yg4m Yg4l Yg4o(Store a e)=false).
{ cbn[Yfc Yg4m];assert(W:Yg4l(Store a e)=true)by(exact((proj1(forallb_forall _ _))marked_push_stores _ Ip)).
now rewrite W. }
destruct(Yfo _ _ _(proj1 parser_push_cut)_ _ _ _ C(proj2 parser_push_cut)Bad Visit)as(q&x&K&At&R).
pose proof(Yc4 Yg4m _ _ _ _ C At K)as Pick;rewrite push_bindings in Pick;destruct Pick as[<-|[]];destruct(Push x At)as(Sh&Room).
exact(proj1(Yg4j x addr(YP _ _ C _ _ At)Sh Room)a e u dst v R Dest Value).
Qed.
End QbPe.
Module QbPf.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEu QaP QyF QaEv QaMo Qvu QaMn QaMu QaMq QaMl QcR QbPc Qci QjO QbU.
Local Opaque guestAst Yh evaluate.
Import QbPd Qbi QbE1 QJn QIP Qa0O QaL.
Import alist.
Import QbPe QoZ Qpx QaO SiteTracker QHG QaT.
Definition push_shape x sh:=match tab_find push_locals x with Some expected=>bool_decide(sh=expected)|None=>true end.
Lemma Yg4r {F}(s:state 64 F)x sh v:YdMF push_locals s ->push_shape x sh=true ->shape_of v=sh ->YdMF push_locals(set_var x v s).
Proof.
intros P Ty<- y sy w Y Found;cbn[set_var set_locals locals]in Found;rewrite FLOOKUP_UPDATE in Found.
destruct(decide _)as[->|_];[injection Found as<-;unfold push_shape in Ty;rewrite Y in Ty;now apply bool_decide_spec in Ty|exact(P _ _ _ Y Found)].
Qed.
Lemma Yg4s {F} p(s t:state 64 F)r:shape_checked p=true ->YdMF push_locals s ->evaluate(p,s)=(r,t) ->resumes r ->YdMF push_locals t.
Proof.
intros Check P Run Ok x sh v X V.
pose proof(YbFR x p Check s t r Run Ok)as Same;unfold YI7 in Same;rewrite V in Same.
destruct(FLOOKUP(locals s)x)as[w|]eqn:Old;[injection Same as ->;exact(P _ _ _ X Old)|discriminate].
Qed.
Lemma Yg4t {F} p(s u:state 64 F)q:shape_checked p=true ->decls_good push_shape p=true ->YdMF push_locals s ->lreach p s q u ->YdMF push_locals u.
Proof.
intros S D P R;assert(I:shape_checked q=true/\decls_good push_shape q=true/\YdMF push_locals u).
{ induction R as[|a st b fin Visit IH Edge];[auto|destruct IH as(C&G&Ts)].
destruct Edge;cbn[shape_checked decls_good]in C,G;try discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply Yg4r;eauto]].
- apply andb_true_iff in G;apply andb_true_iff in C;tauto.
- apply andb_true_iff in G as[_ G];apply andb_true_iff in C as[K C];split;[exact C|split;[exact G|exact(Yg4s _ _ _ _ K Ts H Logic.I)]].
- apply andb_true_iff in G;apply andb_true_iff in C;destruct(negb _);tauto.
- auto.
- split;[exact C|split;[exact G|apply(Yg4s _(dec_clock s0)_ _ C Ts H2);destruct H3 as[->| ->];exact Logic.I]].
- destruct dst as[[sc nm]|];try destruct sc;discriminate C.
- apply andb_true_iff in G as[K G];split;[exact C|split;[exact G|eapply(Yg4r(set_locals(locals s0)u));eauto]].
} tauto.
Qed.
Definition Yg4u(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg4m(fst(snd(snd d)))with[]=>true|_=>YcLx push_shape d&&shape_checked(fst(snd(snd d)))end.
Example push_owners:forallb Yg4u(functions guestAst)=true.
Proof. vm_compute;destruct(excluded_middle_informative(One=One));congruence. Qed.
Theorem Yg4v {F}(en x:state 64 F):code en=Yh ->reached decoder_body en Ya8Y x ->YdMF push_locals x.
Proof.
intros C Hit;destruct(YNo _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ Yg4m Inside eq_refl)as Bad;change(List.In Ya8Y[])in Bad;contradiction.
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ Yg4m Inside eq_refl)as Mark.
pose proof(YP _ _ C _ _ At)as Cs.
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;rewrite Cs in Look.
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool eqn:OK in Look;[injection Look as<- <- <-|discriminate Look].
pose proof((proj1(forallb_forall _ _))push_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg4u in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg4m body);[contradiction|].
apply andb_true_iff in Owner as[G Shape];apply andb_true_iff in G as[Body Params].
refine(Yg4t body _ x Ya8Y Shape Body _ Inside).
intros key sy v T L;cbn[set_locals locals]in L.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in L;destruct(ALOOKUP _ _)as[w|]eqn:A;[injection L as ->|discriminate].
apply ALOOKUP_In in A;apply List.in_rev in A;apply andb_true_iff in OK as[_ OK];apply bool_decide_spec in OK.
pose proof((proj1(forallb_forall _ _))Params _(zip_shapes ps vs key v OK A))as K.
change(push_shape key(shape_of v)=true)in K;unfold push_shape in K;rewrite T in K;now apply bool_decide_spec in K.
Qed.
Definition Yg4w {F}(en:state 64 F)addr:=
(forall x,reached decoder_body en Ya8Y x ->YdM8 x addr) /\
(forall a e u dst v,List.In(Store a e)Yg4p ->reached decoder_body en(Store a e)u ->eval u a=Some(ValWord dst) ->eval u e=Some v ->misses_words addr dst(flatten v)).
Theorem Yg4x {F}(en:state 64 F)addr:code en=Yh ->Yg4w en addr ->Yg4h en addr.
Proof.
intros C[Room Slices];apply(Yg4q en addr C);[|exact Slices].
intros x At;split;[exact(Yg4v en x C At)|exact(Room x At)].
Qed.
End QbPf.
Module QbPg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qh0 Qad QLA SiteTracker QHG QaT QQ QN QJ Qaf Qao Qaa Qaj QJn QbU QbX Qab QoZ QGj QtW QNw Qcs QdA QG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Definition Yg4y(q:prog 64):=match q with|Store(Op Add(Var Local arr::_))e=>bool_decide(arr=strlit "arr") &&match e with|Var Local t=>bool_decide(t=strlit "total")
|Op Add[Var Local p;Var Local off]=>bool_decide(p=strlit "p") &&bool_decide(off=strlit "off")
|_=>false end|_=>false end.
Definition Yg4z(d:funname*(list(varname*shape)*(prog 64*shape))):=match collect_sites Yg4y(fst(snd(snd d)))with|[]=>true|_=>bool_decide(fst d=strlit "rlp_list_to_slices")end.
Example descriptor_owners:forallb Yg4z(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg50 input ctxt initial k root en u de dv dst v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)root en ->mapped en ->collect_sites Yg4y root=[] ->Yg4y(Store de dv)=true ->reached root en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->scratchStart<=w2n addr ->misses_words addr dst(flatten v).
Proof.
intros Decls Origin M NoneAtRoot Mark Hit D V Gap.
destruct(YNo _ _ _ _ Hit)as[Inside|(site&s&f&args&b&ls&rt&At&Here&Entry&Inside)].
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Inside Mark)as E;rewrite NoneAtRoot in E;contradiction.
- pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Inside Mark)as InBody.
pose proof(YP _ _(proj1 M)_ _ At)as C;pose proof Entry as(vs&_&Look&_).
unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:Fn in Look;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof((proj1(forallb_forall _ _))descriptor_owners _(guest_table_in f _ Fn))as Owner.
unfold Yg4z in Owner;cbn[fst snd]in Owner;destruct(collect_sites Yg4y body);[contradiction|].
apply bool_decide_spec in Owner;subst f;destruct YeVk as(rf&Lk).
destruct(entry2w s _ _ _ _ _ args body ls rt Lk C Entry)as(-> &P&Len& ->).
pose proof(reached_child _ _ _ _ _ _ At(YeSI _ _ _ _ _ _ _ Here Entry))as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(YeVm _ u 0 P Len de dv dst v Me
ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(intros y shape0 argv tl st Within;destruct(Ydcu input ctxt initial k y shape0 argv tl st Decls(Yn _ _ _ _ _ _ Origin(Yn _ _ _ _ _ _ Re(Yac _ _ _ _ Within))))as(hp&Ptr&_&Hi&_);exists hp;split;[exact Ptr|split;[lia|exact Hi]])Inside D V)as(_&Below&Scalar).
apply flatten_one;[exact Scalar|intro E;subst addr;change(w2n Yz)with scratchStart in Below;lia].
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
Import Qbt QN QJ Qaf Qaa QaM Qsc Qkp QV2 Qc7 Qss Qdj Qax Qi3 Qix Qao QkV.
Open Scope N_scope.
Import QVN Qno QaF3 Qa0O QIP QG.
Definition Yg51(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example parser_outside_arena_writers:forallb(YaG Yg51 Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg52 {F}(en st:state 64 F)cap:code en=Yh ->Yd8 cap(globals en) ->reached YaY en Ya8Y st ->Yd8 cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybq9 en cap 0).
{ intros u sh tail At _;exact(YbqG en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaY en p s ->
(Yqq p/\Yd8 cap(globals s)) \/excludes_site Yg51 Yl4 p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqE en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yer Yg51 Yl4 parser_outside_arena_writers _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YDu Yg51 Yl4 parser_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaU _ _ parser_outside_arena_writers _ st _ st(YP _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
End QbPh.
Module QbPi.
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
Import QgA QaB QbI Qae QNw Qcs Qad QdA QU QT QN QJ Qao Qaf Qa0M QaY QaC QaL QG Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbE1 QZ QNJ QbX QbG Qvu Qaj Qam QcR.
Local Opaque guestAst Yh.
Import lemmas.
Import QbEC Qais QbED QbEA QaCv Qaa SiteTracker Qci Qj0 Qjq QtW QAf.
Import QbEE QYa QZs Q94 Qvr QNZ Qbv QwY Qzv Qab QbU Qav QKd QtK QQ.
Import QbEF QbEI QbEB.
Import QbEJ QvR Qd0 QBu.
Definition Yg53:=match YfXk with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition Yg54:=match Yg53 with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg55:=match Yg54 with Seq(If _(DecCall _ _ _ _ tail)_)_=>tail|_=>Skip end.
Definition Yg56:=match Yg54 with Seq _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yg57(k:varname)(i:N):exp 64:=Op asm.Add[Var Local k;Const(n2w i)].
Lemma Yg58 {F}(s:state 64 F)k i hp dst:Ya s k hp ->eval s(Yg57 k i)=Some(ValWord dst) ->dst=(hp+n2w i)%w.
Proof. intros H E;cbn[Yg57 eval extra.OPT_MMAP]in E;rewrite H in E;cbn in E;rewrite(proj1 WORD_ADD_0)in E;now injection E. Qed.
Theorem Yg59 input ctxt s0 k en u de dv dst v addr src n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfXk en ->Ya en(strlit "code")src ->Ya en(strlit "code_len")n ->scratchStart<=w2n addr ->lreach YfXk en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin Src Len High L Dest Value.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(SrcU:Ya u(strlit "code")src)by(unfold Ya;rewrite(YiR(strlit "code")YfXk en _ u eq_refl L);exact Src).
assert(LenU:Ya u(strlit "code_len")n)by(unfold Ya;rewrite(YiR(strlit "code_len")YfXk en _ u eq_refl L);exact Len).
change(lreach(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yg53)en(Store de dv)u)in L.
apply YgU in L;destruct L as[[Eq _]|(b&ls&rt&h&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
destruct(YeSX h Sh)as[hp ->].
set(x:=set_var(strlit "h")(ValWord hp)(set_locals(locals en)z))in*.
assert(HU:Ya u(strlit "h")hp).
{ unfold Ya;rewrite(YiR(strlit "h")Yg53 x _ u eq_refl L);unfold x;cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
assert(To:reached QG.entry_call start Yg53 x)by
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)).
cbn[Yg53 YfXk Yi guestFn_set_code]in L;fold Yg54 in L.
apply YeD in L;destruct L as[[Eq _]|[L|(y&Hash&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ To(seq_right_run _ _ _ _ Hash))as Mid.
apply YgU in L;destruct L as[[Eq _]|(b1&ls1&rt1&eq&z1&E1&R1&Sh1&Got1&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Mid(continuation_run _ _ _ _ _ _ _ _ _ _ _ E1 R1 Sh1 Got1))as ToEq.
set(x1:=set_var(strlit "eq")eq(set_locals(locals y)z1))in*.
cbn[Yg54 Yg53 YfXk Yi guestFn_set_code]in L;fold Yg55 Yg56 in L.
apply YeD in L;destruct L as[[Eq _]|[L|(y2&Cond&L)]];[discriminate Eq| |].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_left_run _ _ _))as IfAt.
apply YFB in L;destruct L as[[Eq _]|(w&Guard&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ IfAt(branch_run _ _ _ _ _ Guard))as Alloc.
destruct(negb(bool_decide(w=n2w 0)))eqn:Choose in Alloc,L;[|sfree L].
apply YgU in L;destruct L as[[Eq _]|(bs&lsl&rts&sl&zs&Es&Rs&_&_&L)];[discriminate Eq|].
destruct(YfXM x1(n2w 16)addr(YP _ _ C0 _ _ Alloc)
(Ydcu input ctxt s0 k _ _ _ _ _ D Alloc)High _ _ _ _ _ Es Rs)as(base& -> &Bound&Apart).
assert(Sl:Ya u(strlit "sl")base).
{ unfold Ya;rewrite(YiR(strlit "sl")Yg55 _ _ u eq_refl L);cbn[set_var set_locals locals];try rewrite FLOOKUP_UPDATE;reflexivity. }
unfold Yg55 in L;apply YeD in L;destruct L as[[Eq _]|[L|(y3&_&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
change(FLOOKUP(locals u)(strlit "sl")=Some(ValWord dst))in Dest;rewrite Sl in Dest;injection Dest as<-.
change(FLOOKUP(locals u)(strlit "code")=Some v)in Value;rewrite SrcU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|change(w2n(n2w 16:word 64))with 16 in Apart;intro E;subst;lia].
+apply YeD in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> &_).
pose proof(Yg58 u _ 8 base dst Sl Dest)as ->.
change(FLOOKUP(locals u)(strlit "code_len")=Some v)in Value;rewrite LenU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;change(w2n(n2w 16:word 64))with 16 in Bound,Apart;rewrite Yq in Apart by lia;lia].
- pose proof(reached_child _ _ _ _ _ _ ToEq(seq_right_run _ _ _ _ Cond))as Acc.
apply YgU in L;destruct L as[[Eq _]|(ba&la&ra&va&za&Ea&Ra&Sha&Gota&L)];[discriminate Eq|].
pose proof(reached_child _ _ _ _ _ _ Acc(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ea Ra Sha Gota))as Tail.
unfold Yg56 in L;apply YeD in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Cp.
destruct(Ydd1 input ctxt s0 k(strlit "a")_ after addr D Cp(YP _ _ C0 _ _ Cp)High Copy)as(base&A&Bound&_).
apply YeD in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
pose proof(Yg58 _ _ 48 base dst A Dest)as ->.
change(FLOOKUP(locals after)(strlit "h")=Some v)in Value;rewrite HU in Value;injection Value as<-.
apply flatten_one;[eexists;reflexivity|intro E;subst addr;rewrite Yq in High by(change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbPi.
Module QbPj.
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
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu Qw7 QmZ Qer Qn4 QZs Q2D QbPZ QbPa Qct QAa QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QG QmX Qjv QrW Qet Qb2 Qch Qav Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst baselineSubmission YV2.
Import Qao Qdj QjA QjW QtK QjM QY QG QbPd QZs QAa QCM QXw QX5 QbY Qct QaF QZ Qmy Qap Qa5 QaP QbX Qbn Qaa Qaf QJ QU QbD Qcg.
Import finite_map.
Import QbPf QbPe QbPg Qa0O QIP Qh0 QaT QaMo QyF Qab QbPh QaF3 Qc7 QaMn Qam QcR.
Example slice_descriptor_marks:forallb Yg4y Yg4p=true.
Proof. reflexivity. Qed.
Import QbEF QbEE QbEJ QbEB QbPi QbI5 QbI6 QbIN QbIM QmI QbJR QDb.
Definition Yg5A {F} site f b(en:state 64 F)addr:=f<>strlit "decode_account_from_leaf" ->if bool_decide(f=strlit "increment_nonce")then YfkS(Yi guestFn_increment_nonce)en
else if bool_decide(f=strlit "set_code")then YfkS YfXk en
else if bool_decide(f=strlit "htab_set")then YfjR site=false ->Yfjb site=false ->exists hp r,YLr en hp r
else if bool_decide(f=strlit "recover_authority")then True else Ye0 b en addr.
Lemma Yg5B {F}(start en:state 64 F)rec cap:panSem.code start=Yh ->reached QG.entry_call start YaY en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=cap ->Yd8 cap(globals en).
Proof.
intros C Depth Cur Bound;destruct(YE9 _ _ C Depth)as(_&actual&Name&fp&sp&Fp&Sp&Range).
rewrite Cur in Name;injection Name as<-;exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
Theorem Yg5C input ctxt s0 k en site s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->reached YaY en site s ->YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->scratchStart<=w2n addr ->Yd8(w2n addr)(globals en) ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Within Here Enter Floor Order.
pose proof(Yn _ _ _ _ _ _ Depth Within)as At.
apply(Yg4i input ctxt s0 k site s args b ls rt addr D At Here Enter Floor).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Yg4x(set_locals ls(dec_clock s))addr(proj1 Ms));split.
- intros x Push;pose proof Enter as(vs&_&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _ Within Here Enter)as Inside.
destruct(Yg52 en x(w2n addr)(Qaf.YP _ _(proj1 M)_ _ Depth)Order(Yn _ _ _ _ _ _ Inside Push))as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|split;[lia|right;lia]]].
- intros de dv u dst val Listed Visit Dest Value.
pose proof Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)decoder_code L)as ->.
exact(Yg50 input ctxt s0 k decoder_body(set_locals ls(dec_clock s))u de dv dst val addr D(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Ms
eq_refl((proj1(forallb_forall _ _))slice_descriptor_marks _ Listed)Visit Dest Value Floor).
Qed.
Example nonce_declaration:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yg5D input ctxt s0 k en entry site s f args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaY en ->reached YaY en Yct entry ->reached Yct entry site s ->YN site f args ->QJ.entry_call s f args b ls rt ->scratchStart<=w2n addr ->Yd8(w2n addr)(globals en) ->Yg5A site f b(set_locals ls(dec_clock s))addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Depth Deleg Local Here Enter High Order Sites.
pose proof(Yn _ _ _ _ _ _ Deleg Local)as Within.
destruct(decide(f=strlit "decode_account_from_leaf"))as[->|Diff].
{ exact(Yg5C input ctxt s0 k en site s args b ls rt addr D Depth Within Here Enter High Order). }
specialize(Sites Diff);assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as Root.
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Eq in Sites.
2:{ destruct(bool_decide(f=strlit "set_code"))eqn:Sc in Sites.
2:{ destruct(bool_decide(f=strlit "htab_set"))eqn:S in Sites.
2:{ destruct(bool_decide(f=strlit "recover_authority"))eqn:Rec in Sites;[|exact Sites].
apply bool_decide_spec in Rec;subst f;pose proof(Yn _ _ _ _ _ _ Root Local)as At.
assert(Fn:FLOOKUP Yh(strlit "recover_authority")=Some([(strlit "auth",One)],(YKq,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(Qaf.YP _ _ C _ _ At)Fn Look)as ->.
exact(YfoB input ctxt s0 k _ addr D(YbN _ _ _ _ _ _ _ _ _ At Here Enter)High). }
apply bool_decide_spec in S;subst f;apply(YfkM input ctxt s0 k s args b ls rt addr D Enter(YbN _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Root Local)Here Enter)High).
destruct(YfjR site)eqn:Mark;[exact(YfjV input ctxt s0 k entry site s args b ls rt D Root Local Mark Here Enter)|].
destruct(Yfjb site)eqn:Rec;[exact(Yfjc input ctxt s0 k entry site s args b ls rt D Root Local Rec Here Enter)|exact(Sites eq_refl eq_refl)]. }
apply bool_decide_spec in Sc;subst f.
destruct(YfX9 entry s site args b ls rt(Qaf.YP _ _ C _ _ Root)Local Here Enter)as(-> &src&n&Src&Len&Small).
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfXm input ctxt s0 k entry _ n addr D Root Inside Len Small High).
{ split;[exact(YfkU input ctxt s0 k YfXk _ addr D(Yn _ _ _ _ _ _ Root Inside)High Sites)|intros de dv u dst v;exact(Yg59 input ctxt s0 k _ u de dv dst v addr src n
D(Yn _ _ _ _ _ _ Root Inside)Src Len High)]. }
intros q u xs body loc sh Visit Call E.
exact(Yg5C input ctxt s0 k en q u xs body loc sh addr D Depth(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order). }
apply bool_decide_spec in Eq;subst f.
pose proof Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(Qaf.YP _ _ C _ _(Yn _ _ _ _ _ _ Root Local))nonce_declaration L)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as Inside.
apply(YfXQ input ctxt s0 k _ addr D(Yn _ _ _ _ _ _ Root Inside)High).
apply(YfXY input ctxt s0 k entry _ addr D Root Inside High(YfkU input ctxt s0 k(Yi guestFn_increment_nonce)_ addr D(Yn _ _ _ _ _ _ Root Inside)High Sites)).
intros q u xs body loc sh Visit Call E.
exact(Yg5C input ctxt s0 k en q u xs body loc sh addr D Depth(Yn _ _ _ _ _ _ Deleg(Yn _ _ _ _ _ _ Inside Visit))Call E High Order).
Qed.
End QbPj.
Module Q7n.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNw QRQ QqG Qag Qcc QaF Qah Qap QbY QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QXw QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yg5E {F}(en:state 64 F):code en=Yh ->YfkS Yct en ->forall site s f args b ls rt,reached Yct en site s ->YN site f args ->YbpC f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->forall addr,Yg5A site f b(set_locals ls(dec_clock s))addr.
Proof.
intros C Layout site s f args b ls rt Visit Here Class Diff Enter addr.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Inside.
assert(Child:YfkS b(set_locals ls(dec_clock s))).
{ intros q u g xs body loc sh L H K E;exact(Layout _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside L)H K E). }
unfold YbpC in Class;apply existsb_exists in Class as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
cbn[List.map]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- intros _ _ _;exact(Layout site s _ args b ls rt Visit Here eq_refl Enter).
- intros _;exact Logic.I.
- intros _;destruct(YfX9 _ _ _ _ _ _ _ C Visit Here Enter)as(-> &_);exact Child.
- intros _;pose proof Enter as(vs&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ Visit)nonce_declaration L)as ->;exact Child.
- intros FalseEq;contradiction.
- contradiction.
Qed.
Import QaF6 QVN Qau Qya.
End Q7n.
Module QbPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj Qno QcP QbC Qcl QaEz Qaf Qao QaT Qax Qfe QaK Qam QCb QaF3 Qah Qac Qaa QQ.
Local Opaque evaluate Yh guestAst.
Lemma Yg5F {F}(s t:state 64 F)v:evaluate(Yb9y,s)=(Some(panSem.Return v),t) ->Yy t=Yy s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Yg5G {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start YaY en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep YaY en/\
Yy en=Yy prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Yf2 _ _ _ D P QG.entry_call start en YaY C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybq2 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc4 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yko _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(Yko _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(Yko _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(Yko _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yy s=Yy u5)by(unfold YbA3 in X5;inversion X5;subst;reflexivity).
assert(G6:Yy u5=Yy u6)by(unfold YbA4 in X6;inversion X6;subst;reflexivity).
assert(G7:Yy u6=Yy u7).
{ pose proof(YP _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
unfold Y8J in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg5F _ _ _ H)end. }
assert(G8:Yy u7=Yy u8)by(inversion X8;subst;reflexivity).
change(Yy s=Yy u8);now rewrite G5,G6,G7,G8.
Qed.
End QbPk.
Module QbPl.
Import QdL QaK Qai.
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
Import QG QbC Qah.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbB Qdm Qmi Qe9 Qe2 Qky Qb4.
Import extra.
Import option.
Import QgE.
Import asm.
Import list.
Import alist.
Import Q5C Qfe QlW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY Qah QaK QJ Qe9 QbB.
Import alist.
Import Qaf Qb4 QG QgE Qfe QbC QlW.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdL Qby Qky QCb QlW Qdm Qe2 Q52 Qfe.
Import Qdj QbPk Q85 Qb0R QPW QaEz QbC Qmi Qic Qaf.
Theorem Yg5H {F}(start depth:state 64 F):code start=Yh ->reached QG.entry_call start YaY depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\
reached preparation prep YaY depth/\Yy depth=Yy prep/\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C At;destruct(Yg5G start depth C At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Yko _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbC.after_open_site in Ev;inversion Ev;subst.
destruct(Yko _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YP9 in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Yko _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeel o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YP9=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(Yfh v Sh)as(child& ->)end.
match goal with E:evaluate(Yfv,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
End QbPl.
Module QbPm.
Import QdL QaK Qai.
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
Import QG QbC Qah.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import QbB Qdm Qmi Qe9 Qe2 Qky Qb4.
Import extra.
Import option.
Import QgE.
Import asm.
Import list.
Import alist.
Import Q5C Qfe QlW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY Qah QaK QJ Qe9 QbB.
Import alist.
Import Qaf Qb4 QG QgE Qfe QbC QlW.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai QdL Qby Qky QCb QlW Qdm Qe2 Q52 Qfe.
Import Qdj QbPk Q85 Qb0R QPW QaEz QbC Qmi Qic Qaf QbPl Qb0b Qfn QaX Qa4.
Definition Yg5I {F}(start o:state 64 F)msg:=exists en site w,reached QG.entry_call start Ycj en/\Ya en(strlit "msg")msg/\
Yy o=Yy en/\reached Ycj en root_open o/\
reached QG.entry_call start site w/\Ya w(strlit "msg")msg/\Yy en=Yy w/\
(site=Ye5 \/(site=Yrb(strlit "process_message") /\exists wrapper c sc m,reached QG.entry_call start Yho wrapper/\follows_route YYV Yho wrapper site w/\
In c[Yhl;YcP] /\reached QG.entry_call start c sc/\Ya sc(strlit "m")m/\
Ya wrapper(strlit "msg")m/\Yy wrapper=Yy sc)).
Theorem Yg5J {F}(start o:state 64 F)msg:code start=Yh ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->Yg5I start o msg.
Proof.
intros C Ro Msg;destruct(YefE start o msg C Ro Msg)as(en&Ren&Men&Gen&Path).
destruct(YbRr _ _ _ _ _ start en msg process_callers C Ren Men)as(site&w&In&Rw&Mw&Gw).
exists en,site,w;do 7(split;[assumption|]).
destruct In as[<-|[<-|[]]];[left;reflexivity|right;split;[reflexivity|]].
destruct(YeG _ _ _ _ start w ordinary_route_checked C Rw)as(wrapper&R&Route).
destruct(Yeem _ _ _ _ _ start wrapper route_callers C R)as(c&sc&m&I&Rc&Mc&Mw' &G).
exists wrapper,c,sc,m;auto 9.
Qed.
Theorem Yg5K {F}(start depth:state 64 F):code start=Yh ->reached QG.entry_call start YaY depth ->exists prep o ls rt child t msg,reached QG.entry_call start preparation prep/\
reached preparation prep YaY depth/\Yy depth=Yy prep/\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Yg5I start o msg.
Proof.
intros C At;destruct(Yg5H start depth C At)as(prep&o&ls&rt&child&t&msg&P&Path&Same&Ro&E&Run&Bound&Arg).
exists prep,o,ls,rt,child,t,msg;do 8(split;[assumption|]);exact(Yg5J start o msg C Ro Arg).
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
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qav QAl Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yg5L input ctxt s0 k o ls rt t child(depth:state 64 HostMemory.HostMemory)lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt ->evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yy depth=Yy t ->Ya o(strlit "msg")msg ->Yg1U o msg ->Yj depth child 112=Word msg/\Yg1U depth msg.
Proof.
intros D start U P Ro Enter Run Time Same Arg(key&hp&H&Sized&Base&End&Slot).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
set(en:=set_locals ls(dec_clock o))in*.
assert(V:reached QG.entry_call start Yfv en).
{ eapply reached_child;[exact Ro|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
pose proof(YWU en t _ Run)as Step.
destruct(Y3I start en(lower+1)Map(Yae _ _ _ D)U P V ltac:(lia))as(h&fp&sp& (Ptr&_) &_&Cap&_).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord h))in Ptr.
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(YWT input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Arg ltac:(lia))as(Field&Keep).
assert(C:code o=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Ro).
pose proof(Yar _ _ opening_heap_table(Yfv,set_locals ls(dec_clock o))C opening_heap_check _ t Run)as Heap.
assert(M:memory depth=memory t)by exact(f_equal fst Same).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
split;[unfold Yj;rewrite M;exact Field|].
exists key,hp;split;[unfold Yo;rewrite G,Heap;exact H|].
split;[exact Sized|split;[exact Base|split;[exact End|]]].
unfold Yj;rewrite M,Keep;[exact Slot|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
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
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qb0W Qbr Qav QmT QZ QaX Qa4 Qo9 QJ6 QiV QuT QrL Qfn Qau Qdg Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yg5M input ctxt s0 k sc e w(o:state 64 HostMemory.HostMemory)msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yhl sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->reached QG.entry_call start Yho e ->Ya e(strlit "msg")msg ->Yy e=Yy sc ->follows_route YYV Yho e(Yrb(strlit "process_message"))w ->memory o=memory w ->exists te,Yg1 o msg te.
Proof.
intros D start U P Rc Time Mc Re Me Same Route MemO.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YIt start sc msg lower M(Yae _ _ _ D)Rc U P Time Mc)as(ptr&_&Region&Field).
destruct(Y8T input ctxt s0 k sc msg lower D Rc U P Time Mc)as(te&_&TEnd&MEnd&E&Z).
assert(Gl:globals e=globals sc)by exact(f_equal snd Same).
assert(Mem:memory e=memory sc)by exact(f_equal fst Same).
pose proof(Y0i sc e msg Gl Region)as Reg.
assert(C:code e=Yh)by exact(YP _ _(proj1 M)_ _ Re).
change(follows_route(YoK++[seq_first;conditional_no])Yho e(Yrb(strlit "process_message"))w)in Route.
destruct(YGZ _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
assert(Cell:Yj e msg 24=Word ptr)by(unfold Yj;rewrite Mem;exact Field).
destruct(YPY e mid r msg ptr C Me Reg Cell Pre)as(-> &_).
pose proof(Yeey _ _ _ Tail)as ->.
destruct Reg as(hp&fp&sp&Ptr&Ord&Ext).
destruct(YK8 e mid YdG hp fp sp C Ptr Ord Pre)as(_&_&_&Keep).
exists te;split;[exact MEnd|split;[exact TEnd|]].
split;unfold Yj;rewrite MemO,Keep,Mem;[exact E|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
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
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qb0W Qav QmT QZ QaX Qa4 Qo9 QJ6 QiV QuT QrL Qfn Qau Qdg Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPo Qb0b QaNb QaKk QaM.
Definition Yg5N {F}(start o:state 64 F)msg:=exists en w,reached Ycj en root_open o/\Yy o=Yy w/\
((reached QG.entry_call start Ye5 w/\Ya w(strlit "msg")msg/\reached Ye5 w Ycj en) \/
(exists sc e,reached QG.entry_call start YcP sc/\Ya sc(strlit "m")msg/\
reached YcP sc Yho e/\Ya e(strlit "msg")msg/\Yy e=Yy sc/\
follows_route YYV Yho e(Yrb(strlit "process_message"))w/\
reached(Yrb(strlit "process_message"))w Ycj en)).
Theorem Yg5O input ctxt s0 k o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->
(exists te,Yg1 o msg te) \/Yg5N start o msg.
Proof.
intros D start U P Ro Time Omsg.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YefE start o msg C Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(YefF _ _ _ _ _ start en process_callers C Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yy o=Yy w)by exact(eq_trans Gen Gw).
destruct I as[<-|[<-|[]]];[right;exists en,w;split;[exact Path|split;[exact Data|left;auto]]|].
destruct(YeG _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(YefF _ _ _ _ _ start e route_callers C Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(YcSQ _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- left;apply(Yg5M input ctxt s0 k sc e w o _ lower D U P Rc);[|exact Mc|exact Re|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcHJ _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(YaE _ _ _ _ Pc);pose proof(YaE _ _ _ _ Steps);pose proof(YaE _ _ _ _ Pw);pose proof(YaE _ _ _ _ Path);lia.
- right;exists en,w;split;[exact Path|split;[exact Data|right;exists sc,e;auto 8]].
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
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPn Qe2 Qdj QaM QaF Qcc QqG QPW QbPp QAl.
Definition Yg5P {F}(start:state 64 F)lower:=forall o msg,reached QG.entry_call start root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->Yg5N start o msg ->(exists te,Yg1 o msg te) \/Yg1U o msg.
End QbPq.
Module QbPr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qav QAl Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPl QbPk QaEz QlW Qdj Q85 Qb0R Qic.
Theorem Yg5Q {F}(start prep:state 64 F):code start=Yh ->reached QG.entry_call start preparation prep ->exists o ls rt child t msg,reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C P.
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Yko _ _ _ _ _ First C P eq_refl)as(v&Pv&Ev).
unfold QbC.after_open_site in Ev;inversion Ev;subst.
destruct(Yko _ _ _ _ _ Mid C Pv eq_refl)as(w&Pw&Ew).
unfold YP9 in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Yko _ _ _ _ _ Upper C Pw eq_refl)as(o&Ro&Edge).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeel o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YP9=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(Yfh v Sh)as(child& ->)end.
match goal with E:evaluate(Yfv,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists o,ls,rt,child,z,msg end.
split;[exact Ro|split;[assumption|split;[assumption|auto]]].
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
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPn Qe2 Qdj QaM QaF Qcc QqG QPW QbPp QAl QbPq QbPr.
Theorem Yg5R input ctxt s0 k prep(depth:state 64 HostMemory.HostMemory)lower ev msg te count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5P start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy depth=Yy prep ->YF depth ev ->Yj depth ev 112=Word msg ->Yj depth msg 8=Word te ->Yj depth te 152=Word count ->count<>n2w 0 ->Yg1U depth msg.
Proof.
intros D start U P Cases At Time Same Active Message Env Count Pos.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yg5Q start prep C At)as(o&ls&rt&child&t&m&Ro&Enter&Run& -> &Named).
change(lower<=clock t)in Time;rename Time into T.
change(Yy depth=Yy t)in Same.
destruct(Y1R input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
unfold YF in Active;rewrite G,Ev in Active;injection Active as<-.
pose proof(YWU _ _ _ Run)as Step.
change(clock t<clock o-1)in Step.
assert(To:lower+1<=clock o)by lia.
assert(Choice:(exists env,Yg1 o m env) \/Yg1U o m).
{ destruct(Yg5O input ctxt s0 k o m(lower+1)D U P Ro To Named)as[Empty|Ordinary];[now left|exact(Cases o m Ro To Named Ordinary)]. }
destruct Choice as[(env&Empty)|Recipient].
- destruct(Yd3a input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T m env Named Empty)as(Link&_&_&E&Z).
assert(M:memory depth=memory t)by exact(f_equal fst Same).
unfold Yj in Message,Env,Count;rewrite M in Message,Env,Count.
unfold Yj in Link,E,Z;rewrite Link in Message;injection Message as<-.
rewrite E in Env;injection Env as<-;rewrite Z in Count;injection Count as<-;contradiction.
- destruct(Yg5L input ctxt s0 k o ls rt t child depth lower m
D U P Ro Enter Run T Same Named Recipient)as(Link&Words).
rewrite Link in Message;injection Message as<-;exact Words.
Qed.
End QbPs.
Module QM4.
Import Base.
Import words.
Import panSem.
Import QY QdB QaR.
Definition YL0 {F}(s:state 64 F)(bs tx msg fence first:word 64):Prop:=exists from(regions:word 64->N->Prop),Yj s msg 16=Word from/\Yb6 20 regions from/\
Y7 s bs tx msg fence first regions.
Import Qbo Qae Qvd QZ.
Open Scope N_scope.
Lemma Yg5S {F}(s t:state 64 F)bs tx msg fence first h top:YL0 s bs tx msg fence first ->table_heap_frame s t h top ->w2n msg+176<=w2n h ->YL0 t bs tx msg fence first.
Proof.
intros(sender&regions&Cell&Query&Group)Frame Limit.
pose proof Group as(h0&os&fs&ws&H0&A&_).
pose proof(eq_trans(eq_sym H0)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
exists sender,regions;split.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact Cell|rewrite Yq by(pose proof(w2n_lt h0);lia);lia].
- split;[exact Query|exact(YFN s t bs tx msg fence first h0 top regions Group H0(table_heap_after _ _ _ _ Frame) (table_heap_aligned _ _ _ _ Frame) (table_heap_span _ _ _ _ Frame) (table_block_pointer _ _ _ _ Frame)
(table_transaction_pointer _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_older_words _ _ _ _ Frame))].
Qed.
End QM4.
Module QHr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QRk Q3C QtD QgN Qb1 Qar Qez Qca Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab.
Open Scope N_scope.
Import QeE QP9 QFg QFE Qjn Qb2u QY Qad.
Definition Yg5T {F}(e:state 64 F)(bs:word 64):=exists tx key,Ya e(strlit "tx")tx/\Yj e tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg5U {F}(e site:state 64 F)msg bs:YelR site msg(YeoE e) ->Yg5T e bs ->YelR site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros(key&Target&Dest&Safe&FromTx)(tx&actual&Named&Cell&Range).
specialize(FromTx tx Named);rewrite Cell in FromTx;injection FromTx as<-.
exists actual;split;[exact Target|split;[exact Dest|]];destruct Range as[Zero|Range];[now left|].
destruct Safe as[Zero|Low];[now left|right;lia].
Qed.
Import Qtn QgF Qc0 QaA Qmi QY QM4.
Definition YNj {F}(start site:state 64 F)bo arr pl rows n bs c protected:=exists tx log buf directory floor fence e,reached QG.entry_call start Yeb e/\reached Yeb e YcP site/\Yo e fence/\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)YbC=Some(ValWord buf) /\
w2n buf+64<=w2n tx/\w2n arr+128<=floor/\
Ya1 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ygd site bs pl rows n bo arr tx log buf c directory floor(w2n fence) /\
YfpP site bs pl rows n bo arr tx log buf c directory floor fence/\
(forall msg first,YMk site msg fence first ->YaT site bs tx msg fence first(YLy(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr) /\Y9y site bs tx fence/\storage_before site tx fence) /\
exists msg first,Ya site(strlit "m")msg/\YMk site msg fence first/\(exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216) /\YL0 site bs tx msg fence first/\(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) /\YelR site msg(fun key=>key=n2w 0 \/sourceBase<=w2n key/\w2n key+20<=w2n bs).
Lemma Yg5V {F}(start site:state 64 F)bo arr pl rows n bs c protected msg:YNj start site bo arr pl rows n bs c protected ->Ya site(strlit "m")msg ->exists gas,Yj site msg 40=Word gas/\w2n gas<=16777216.
Proof.
intros(tx&log&buf&dir&floor&fence&e&_&_&_&_&_&_&_&_&_&_&_&m&first&Named&_&Cap&_)Ptr.
unfold Ya in Named,Ptr;rewrite Ptr in Named;injection Named as<-;exact Cap.
Qed.
End QHr.
Module QbPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qb0W Qbr Qav QmT QZ QaX Qa4 Qo9 QJ6 QiV QuT QrL Qfn Qau Qdg Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qaa Qbr QaM QvS Quk QHr QFE Qc0 Qjn.
Local Lemma Yg5W(key:word 64):sourceBase<=w2n key ->key<>n2w 0.
Proof. intros Low ->;vm_compute in Low;intuition congruence. Qed.
Theorem Yg5X {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcP sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YNj start sc bo arr pl rows n bs c protected ->reached YcP sc Yho e ->Yy e=Yy sc ->follows_route YYV Yho e(Yrb(strlit "process_message"))w ->Yy o=Yy w ->
(exists te,Yg1 o msg te) \/Yg1U o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&_&_&Install&mv&first&Named&Warm&_&_&Empty&key&Target& (Dest&_) &Safe).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as((top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_) &_).
assert(Reg:YpF sc msg).
{ apply(Ybdn start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YL3 start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y0i sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yo in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yh)by exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc Entry)).
change(follows_route(YoK++[seq_first;conditional_no])Yho e(Yrb(strlit "process_message"))w)in Route.
destruct(YGZ _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVo e mid r C Pre)as(_& ->).
pose proof(Yeey _ _ _ Tail)as ->.
destruct(YK8 e mid YdG top fp sp C Ptr Ord Pre)as(New&_&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
destruct Safe as[Zero|(Low&High)].
- left;rewrite Zero in Target;destruct(Empty Target)as(Sized&Gap&Link&Z).
exists fence;split;[exact Sized|split;[exact Gap|]];split;unfold Yj;rewrite Mo,Keep,Me;
[exact Link|rewrite Yq by(pose proof(w2n_lt top);lia);lia|exact Z|rewrite Yq by(pose proof(w2n_lt top);lia);lia].
- assert(Ne:key<>n2w 0)by exact(Yg5W key Low).
right;exists key,(Yab top(n2w 96));split;[unfold Yo;rewrite Go;exact(proj1 New)|].
split;[lia|split;[exact Low|split;[lia|]]];unfold Yj;rewrite Mo,Keep,Me;[exact(Dest Ne)|].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
Qed.
End QbPt.
Module Qul.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU Qb0W Qbr Qav QmT QZ QaX Qa4 Qo9 QJ6 QiV QuT QrL Qfn Qau Qdg Qdm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qaa Qbr QaM QvS Quk QHr QFE Qc0 Qjn.
Import QbPt QbPq QbPp Qw3.
Definition Yg5Y {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YNj start sc bo arr pl rows n bs c protected.
Definition Y9D {F}(start:state 64 F)lower:=forall w msg,reached QG.entry_call start Ye5 w ->lower<=clock w ->Ya w(strlit "msg")msg ->
(exists te,Yg1 w msg te) \/Yg1U w msg.
Lemma Yg5Z {F}(s t:state 64 F)msg:Yy t=Yy s ->Yg1U s msg ->Yg1U t msg.
Proof.
intros D(key&hp&H&Msg&Low&High&Slot).
exists key,hp;split;[unfold Yo;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[exact Msg|split;[exact Low|split;[exact High|unfold Yj;rewrite(f_equal fst D:memory t=memory s);exact Slot]]].
Qed.
Theorem Yg5a {F}(start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg5Y start lower ->Y9D start lower ->Yg5P start lower.
Proof.
intros M B U P Catalog Create o msg Ro Time Name(en&w&Path&Same& [Creation|Call]).
pose proof(YaE _ _ _ _ Path)as ToOpen.
- destruct Creation as(Rw&Mw&Pw);pose proof(YaE _ _ _ _ Pw).
destruct(Create w msg Rw ltac:(lia)Mw)as[(te&Empty)|Words].
+left;exists te;unfold Yg1,Yj;rewrite(f_equal fst Same:memory o=memory w);exact Empty.
+right;exact(Yg5Z w o msg Same Words).
- destruct Call as(sc&e&Rc&Mc&Entry&Me&G&Route&Pw).
pose proof(YaE _ _ _ _ Path);pose proof(YaE _ _ _ _ Pw);pose proof(YMJ _ _ _ _ _ Route);pose proof(YaE _ _ _ _ Entry).
assert(T:lower<=clock sc)by lia.
destruct(Catalog sc Rc T)as(bo&arr&pl&rows&n&bs&c&prot&Cat).
exact(Yg5X start sc e w o msg lower bo arr pl rows n bs c prot M B U P Rc T Mc Cat Entry G Route Same).
Qed.
End Qul.
Module Qej.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNw QRQ QqG Qag Qcc QaF Qah Qap QbY QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QXw QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb.
Open Scope N_scope.
Local Opaque evaluate.
Import QaF6 Qau Qya Q7n QbX QZs QX5 QbNw Qc7 QbY QXw QNJ QNZ Q6f QaK Qfe Qai QdL QbPs QbPq Qul.
Definition depth_authorizations {F}(en:state 64 F):=forall ev msg te count,YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached YaY en Yct entry ->Yg1U en msg/\Yfw6 entry.
End Qej.
Module QbPu.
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
Import QZ Qoj QcA QGk QoJ Qcc Qag Qap Qnr Qdu QJ Qaf QN QT QiF QvT SiteTracker QbX QoZ QoI QvF Qbt Qao.
Open Scope N_scope.
 
Fixpoint ev_stores_avoid_handles_buf(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_buf se a&&ev_stores_avoid_handles_buf se b|While _ b=>ev_stores_avoid_handles_buf se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_buf((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_buf(srem key se)b|Store dst value=>match Yju dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end|_=>true
end.
Local Lemma Yg5b {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_buf se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_buf se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_buf]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YEG _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YFc(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YFc(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y8K se s _ key Shape);intros x Apart.
rewrite YgA by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YEG se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yg5c {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_buf se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yg5b a u b t se' Ok Exact Edge).
Qed.
Theorem Yg5d {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_buf se root=true ->sok se start ->lreach root start(Store dst value)s ->Yju dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yg5c root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_buf]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydj9 se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_buf:forallb(fun item=>negb(Y0a(fst item)) ||ev_stores_avoid_handles_buf(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Strategy opaque[Y0a].
Local Lemma Yg5e {F}(s:state 64 F)f args body ls rt:code s=Yh ->Y0a f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_buf(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yh f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_buf _(QoZ.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QCA Q5A.
Theorem Yg5f {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yh ->YoT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->Yju e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YCs caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(YdAm u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YNo body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(Yg5d body(set_locals ls(dec_clock caller))u(params f)e value offset v(Yg5e caller f args body ls rt Code(YeSp f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yh).
{ exact(YP body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeSq caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Yg5d b(set_locals als(dec_clock s))u(params g)e value offset v(Yg5e s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdJO;rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbPu.
Module Qpv.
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
Import QQ9 QGk QoJ Qcc Qag Qap Qnr Qdu QJ Qaf QN QT QiF QvT SiteTracker QbX QoZ QoI QvF Qbt Qao.
Open Scope N_scope.
Import QayD QCA QZ.
 
Import QMi QbPu.
 
Definition Yg5g(ev a:word 64) :=YeTF ev a \/(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem Yg5h {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yh ->YoT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->Yg5g ev a ->Yju e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeTG caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact(Yg5f caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem Yg5i {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yh ->YoT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yju dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Yod a s pc ls0) ->Yod a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeSn summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry)
(YeSr caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yju e)as[offset|]eqn:Place.
*exact(Yg5h caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(YjX _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YYd.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QvF QDM QxP QayE Qnq QdT Qfb Qd5 Qap Qbt QbX Qm8 SiteEm QJ QN QT.
Import QG9.
Local Example buffer_read_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg5j {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yh ->YyA f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Yod a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeTI s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YyA in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeT3 s t f args body ls rt r Code Heap Entry Run a).
- apply(YFv s f args body ls rt a Code Entry).
exact(YeTD s f args body ls rt scratchStart rs(Yru _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yru in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YFv s _ args body ls rt a Code Entry).
exact(YdkK s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YFv s _ args body ls rt a Code Entry).
exact(YdkL s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdkN s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeT4 s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvZ in Eq
by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qpv.
Module QbPv.
Import QMi.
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
Import QgC Qv4 QY2 QxP QiF QBB QIv QoJ Qq6 QCA QG9 QHK QvF Qap QG QJ Qao Qaf QN QT QQ.
Open Scope N_scope.
Local Opaque evaluate.
Import QbB1 Qpv.
Local Example batch1_call_check_bf:forallb(fun r=>YRZ isW1(QgC.bodyof r)(rootS r)YyA)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_bf:YRZ isW3(QgC.bodyof b2R)b2S YyA=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg5k r:In r closed ->YoT r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem Yg5l input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5k r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(Yg5i isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y9f isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(YdzP r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzO r Batch)).
- exact(YdzQ r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW1(QgC.bodyof r)en(rootS r)YyA b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_bf r Batch)At Called Summary)as Standard.
pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdzR r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg5j s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem Yg5m input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->Yod a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoT b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller b2R args(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(Yg5i isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGG).
- exact(YfGH scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW3(QgC.bodyof b2R)en
b2S YyA b be p s f actual(proj1 Map)batch4_call_check_bf At Called Summary)as Standard.
pose proof(YCs caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfGI scratchStart en(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg5j s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbPv.
Module QbPw.
Import QMi.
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
Import QzN QgC QxP QiF QIv QoJ Qq6 QCA QG9 QHK QvF Qap QbB2 QvT Qci Qax Qaa Qfb QdT QG QJ Qao Qaf QN QT QQ QaP Qnr QbX Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbB3 Qpv QbPv.
Local Definition Yg5n f:=memb f(strlit "divmnu"::dvC).
Local Definition Yg5o(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_bf:forallb(YaG Yg5o Yg5n)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition Yg5p f:=YyA f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_bf:forallb(fun r=>YRZ isW1(QgC.bodyof r)(rootS r)Yg5p)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg5q r:In r closed2 ->YoT r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yh.
Theorem Yg5r input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5q r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(Yg5i isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y9f isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzn r Batch)).
- exact(Ydzp r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isW1(QgC.bodyof r)en(rootS r)Yg5p b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg5p in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydzq r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yg5j s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YFv s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yju de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QgC.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(Yg5h caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YYd.
pose proof(Ye0A r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site Yg5o Yg5n bd=true).
{ exact(Yer _ _ division_without_bytes_bf _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes_bf bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiE a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiE a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGR input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(YiE a(memory s a))Fits Own).
Qed.
End QbPw.
Module QbPx.
Import QMi.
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
Import Qv4 QgC QxP QiF QIv QoJ Qq6 ShaEffect RmdEffect QAg QAz QIK Qfb QdT QCA QGk QG9 QHK QvF Qap Qnr QG QJ Qao Qaf QN QT QQ Qad Qae Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbB0 Qpv QbPv QbPw.
Local Definition Yg5s:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_bf:forallb(fun f=>YyA f||memb f Yg5s)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_bf:forallb(fun r=>forallb(fun f=>YeTJ isW3(QgC.bodyof r)(rootS3 r)f(fun _=>false))Yg5s)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yh.
Local Lemma Yg5t f:isW3 f=true ->YyA f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f Yg5s.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yru in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_bf f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yru;exact Other.
- apply Yru in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma Yg5u r:In r closed3 ->YoT r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yg5v input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(Yg5u r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller r args(QgC.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yh)by exact(proj1 Map).
refine(Yg5i isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y9f isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_bf(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSL r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSN r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(Yg5t f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSO r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yg5j s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTq r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTr r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_bf r Batch)as Check.
exact(Bool.diff_false_true(YeTL isW3(QgC.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbPx.
Module QbPy.
Import QMi.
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
Import Q8c QgC Qv4 QxP QiF QD2 QbB7 QoJ QCA QGk QG9 QHK Qnq QvF Qap QG QJ Qao Qaf QN QT Qaa QQ Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import Q92 Qpv QbPv QbPw QbPx.
Local Definition Yg5w f:=YyA f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_bf:forallb(fun r=>YRZ isWB(QgC.bodyof r)nSB Yg5w)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg5x r:In r closed5 ->YoT r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yh.
Local Lemma Yg5y {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition Yg5z {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yh ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->Yod a s body ls.
Theorem Yg60 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(QgC.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(QgC.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->Yg5z s actual body als art a) ->Yod a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(Yg5x r Batch)as Name.
assert(Mark:YL5 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH5 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yh)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(Yg5i isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(QgC.bodyof r)en[] [] (proj1 Map)scratch_word_bf(N.le_refl _)Heap(YfGJ r Batch)Room(okH5 _ _)(sok5 _)(YfGK)).
- exact(YfGL r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YTc isWB(QgC.bodyof r)en nSB
Yg5w b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_bf r Batch)At Called Summary)as Checked.
unfold Yg5w in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YCs caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfGM r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yg5j s f _ bd als art ev a rs Cs Standard(Yg5y s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH6 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGM r scratchStart en Batch(proj1 Map)scratch_word_bf(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydl s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbPy.
Module QbPz.
Import QMi.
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
Import QBu QFq QgC Qv4 QiF QEp LinRel QCA QGk QG9 QHK Qnq QvF Qap QDM QdT Qfb QqK QIv QwQ QBd QJ Qao Qaf QN QT QG QQ Qm8 SiteEm QoJ QU Qq6.
Open Scope N_scope.
Local Opaque evaluate.
Import QxV Qpv QbPv QbPw QbPx QbPy.
Local Definition Yg61 f:=YeT0 f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_bf:YRZ isWR(QgC.bodyof mR)rS Yg61=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_bf:YoT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_bf:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_bf:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_bf:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_bf:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_bf:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_bf:FLOOKUP Yh(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yi guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yh.
Local Lemma Yg62 {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma Yg63 {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YSJ scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(Yg62 _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(Yg62 _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSe vs j 1%Z[]len AtL),YeSd in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma Yg64 {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma Yg65 {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yh ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yh f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YO8 _ _ Shape).
Qed.
Local Lemma Yg66 {F}(s:state 64 F)f args body ls rt params rt0:code s=Yh ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yh f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(Yg64 _ _ _ Args).
exact(Yg65 s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma Yg67 {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YSJ scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yod a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg66 s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_bf))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydl s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydl s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_bf eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(Yg63 s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFv s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeM(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_bf;lia)ltac:(lia)).
Qed.
Local Lemma Yg68 {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YSJ scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yod a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg66 s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_bf))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydl s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_bf eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydl s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_bf eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(Yg63 s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFv s _ _ _ ls rt a Code Enter).
refine(YcNy(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_bf;lia.
- lia.
Qed.
Local Lemma Yg69 {F}(s:state 64 F)args vs body ls rt a:code s=Yh ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YSJ scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Yod a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(Yg66 s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_bf))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_bf eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_bf eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_bf eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydl s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_bf eq_refl eq_refl)as(off&_&_&Offset).
pose proof(Yg63 s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_bf Enter Run Flow)as(ret& ->).
pose proof scratch_word_bf as Narrow.
destruct(YbVH(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition Yg6A(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition Yg6B {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yh ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->Yg6A vs scratchStart ->Yod a s body ls.
Theorem Yg6C input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(QgC.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->
@Yg6B HostMemory.HostMemory a ->Yod a caller(QgC.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTL input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_bf Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yh)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_bf;lia).
refine(Yg5i isWR caller mR args _ ls rt ev a Code modular_portable_bf Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(QgC.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeSa)retsR_sound rrelR_sound).
- exact(YeSb scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjX isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en Code _ _ AtSite)as Cs.
pose proof(YTc isWR(QgC.bodyof mR)en rS
Yg61 b be p s f actual Code modular_helpers_checked_bf At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeSc scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold Yg61 in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeT3 s out f actual bd als art r Cs Heap Enter Run a).
+apply Yru in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YCs caller mR args _ ls rt ev Code modular_portable_bf Entry Active
_ _ AtSite)as Current.
exact(Yg5j s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(Yg69 s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg67 s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(Yg68 s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(Yg65 s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_bf))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeSf scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbPz.
Module QqP.
Import QMi.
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
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ Qcc Qag Qap QG QJ Qao Qaf QN QT Qaa QiF Qci QaP QaU Qm8 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz.
Local Definition Yg6D:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_bf:forallb(fun f=>memb f Yg6D)YeQl=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg6E f:YoT f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoT;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yru _ _(proj1(forallb_forall _ _)portable_cases_checked_bf f In))as Cases.
unfold Yg6D in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_bf:Ymw(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma Yg6F input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yh.
Proof. intro D;change(code initial=Yh);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yh.
Theorem Yg6G input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yhh ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->let en:=set_locals ls(dec_clock caller)in
@Yg6B HostMemory.HostMemory a ->evaluate(Yhh,en)=(r,t) ->Yaf r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(Yg6F input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yhh en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_bf)as Preserve.
pose proof(YfGF en t r(YiE a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yal _ _(proj1 active_writer_table)Yhh en
p s Code Preserve At));exact Active. }
pose proof(YP Yhh en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(Yg6E f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(Yg5l input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(Yg5r input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(Yg5v input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(Yg5m input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(Yg60 input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHx input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(Yg6C input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
Import QnA QZ.
 
End QqP.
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
Import Qam QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition dispatch_cell_callee f:=YbSb f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeN(YlJ YbSb)dispatch_cell_callee Ykq=true.
Proof. vm_compute;reflexivity. Qed.
Import QMi Qpv QqP.
Theorem Yg6H input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Ykq mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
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
*rewrite(Yg6G input ctxt initial k p s args ls rt ev a rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y1O a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End QbQ0.
Module Qrd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qak Qj4 QY Q8X.
Local Opaque guestAst.
Import QMi Qpv QbQ0.
Theorem Yg6I input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yg5g ev a ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YW1 en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(Yg6H input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qrd.
Module Qxu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import QKv QxD QCq QVi QcW Qeh Qak FrameIterationWork QbZ QaJ Qba Qbk QP3 Qj2 QU QT QN.
Open Scope N_scope.
Definition Yg6J x:=negb(x=?86) &&negb(x=?87) &&negb(existsb(N.eqb x)YfUb) &&negb(x=?81).
Definition Yg6K:=List.filter Yg6J YfUq.
Example funded_residual_bytes_checked:Yg6K=
[32;49;55;57;59;60;62;63;71;82;83;84;85;93;94;160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. unfold Yg6K;rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.
Definition Yg6L {F}(s:state 64 F):=exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
List.In(w2n b)Yg6K.
Local Lemma Yg6M(test bank:N->bool)x:x<256 ->bank x=false ->test x=true ->List.In x(List.filter test(List.map N.of_nat(List.filter(fun i=>negb(bank(N.of_nat i)))YzK))).
Proof.
intros Range Bad Keep;apply filter_In;split;[|exact Keep].
apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|now rewrite N2Nat.id,Bad].
Qed.
Lemma Yg6N {F}(s t:state 64 F)j:after_mload_cases s t j ->YbP s t j \/Yg6L s.
Proof.
intros([Clean|([Clean|(pc&b&Pc&Fetch&Bad&J&Ji)] &NoAr)] & [Clean0|NoLoad]);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
refine(Yg6M Yg6J Yp9(w2n b)_ Bad _).
- exact(w2n_lt b).
- assert(A:existsb(N.eqb(w2n b))YfUb=false).
{ destruct(existsb _ _)eqn:E;[|reflexivity];exfalso;apply NoAr.
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exists pc,b;auto. }
assert(L:w2n b<>81).
{ intro E;apply NoLoad;exists pc;split;[exact Pc|].
change(eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch.
now rewrite E in Fetch. }
apply N.eqb_neq in J,Ji,L;unfold Yg6J;now rewrite J,Ji,A,L.
Qed.
End Qxu.
Module QrM.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ Qcc Qag Qap QG QJ Qao Qaf QN QT Qaa QiF Qci QaP QaU Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QZ QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW Qey.
Import QNz QmL.
Open Scope N_scope.
 
Theorem Yg6O input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall s t ev,reached QG.entry_call start preparation s ->YF s ev ->lower<=clock t ->evaluate(preparation,s)=(None,t) ->YfBS s t ev) ->
(forall s t ev,reached QG.entry_call start Yce s ->YF s ev ->lower+1<=clock t ->evaluate(Qb4.start_call,s)=(None,t) ->YfBS s t ev) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4c head.
Proof.
intros D start U P Prep Begin head At Time ev rec E Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YcME _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
destruct(YbdZ start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybda start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YdhC input ctxt s0 k lower s D U P Site ltac:(lia))as(child&r&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Bank).
pose proof(YMT s post(YP _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybl _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
assert(Head:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals head)key=FLOOKUP(globals x)key).
{ intros key[->| ->];rewrite(f_equal snd End:globals head=globals y).
- exact(Yar _ _(proj1 active_writer_table)(Qb4.start_call,x)(YP _ _(proj1 M)_ _ Xt)eq_refl _ _ Call).
- exact(Yar _ _(proj2 active_writer_table)(Qb4.start_call,x)(YP _ _(proj1 M)_ _ Xt)eq_refl _ _ Call). }
unfold YF in E,Ev;rewrite Head,KeysX,Ev in E by auto;injection E as<-.
rewrite Head,KeysX,R in Cur by auto;injection Cur as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbK _ _ _ _ _ _(YdC z _ r 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Fields:YfBS s head child).
{ intros a A;rewrite(f_equal fst End:memory head=memory y).
rewrite(Begin x y child Xt ltac:(unfold YF;rewrite KeysX by auto;exact Ev)ltac:(lia)Call a A).
rewrite Keep;[rewrite(f_equal fst Eq:memory z=memory post);exact(Prep s post child Site Ev ltac:(lia)Run a A)|].
pose proof(proj2(Yevg child r a Fr Gap A))as Above.
intro Bad;subst a;rewrite Yq in Above by(pose proof(w2n_lt child);lia);lia. }
destruct(Ye0P start head(proj1 M)At)as(r0&R0&fp&top&Fp&Top&Order).
rewrite Head,KeysX,R in R0 by auto;injection R0 as<-.
pose proof(Yn _ _ _ _ _ _ At(Yck head _(prefix_entry head)))as Loop.
destruct(Ymp start _ Yb7(lower+1)M(Yae _ _ _ D)U P eq_refl Loop Time)as(h&f&sp& (_&Fp' &_) &_&_&Floor&_);change(FLOOKUP(globals head)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp'.
rewrite Fp in Fp';injection Fp' as<-.
split.
- apply(YfBP s head child Stack Fields);exists fp,top;intuition lia.
- destruct Bank as(b&cap&top0&B&C&_&_&Side).
exists b,cap,top;assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj s child i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia.
Qed.
 
Import Q0c QdF QbK QlN Q6g Qd3 Qiz QqU Qd2.
 
End QrM.
Module QvN.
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
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu Qw7 QmZ Qer Qn4 QZs Q2D QbPZ QbPa Qct QAa QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QG QmX Qjv QrW Qet Qb2 Qch Qav Qaj QQ QT QN QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst baselineSubmission YV2.
Import Relations.Relation_Operators.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Definition Yg6P {F}(x y:state 64 F):=Yam Yap x=true/\ evaluate(YU,dec_clock x)=(None,y).
Definition Yg6Q {F}(start target:state 64 F):=exists head before after,reached QG.entry_call start driver head/\Qbx.driver_prefix head before/\
Yg6P before after/\Yam Yap after=true/\
31<=YfO3 before/\YfO3 after<31/\
clos_refl_trans _ Yg6P after target.
Definition Yg6R {F} root(start:state 64 F)credit:=forall s t b price n,let e:=opcode_returned b price in
reached root start Yb7 s ->mapped s ->YlV s ->clock s<>0 ->evaluate(YU,dec_clock s)=(None,t) ->YlV t ->YrZ(dec_clock s)t e ->YayR e ->YeP s n ->2^64<=n<=credit ->Yg4T s t ->
(exists ev,YF s ev/\w2n(Yaa(memory s)ev 64)=18446744073709551615) ->Yg4V s b ->Yg6Q start s ->exists m,YeP t m/\m<n.
End QvN.
Module QbQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbIT QaR Qax9 QdC Qgg Qc6 QdF QZp QJ Qao Qaf QG Qga QaA Qbd QaW QaQ QU QaH QY.
Open Scope N_scope.
Definition Yg6S {F}(start:state 64 F):=forall en site s xs b ls rt,reached QG.entry_call start YaI en ->reached YaI en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->let call:=set_locals ls(dec_clock s)in exists bs tx msg fence first owns,Y7 call bs tx msg fence first owns/\
(forall ev tab key,YDU call warm_addresses ev tab key ->Yan call msg 152 tab).
Theorem Yg6T {F}(start:state 64 F):Yg6S start ->YfBw start.
Proof.
intros Rows en site s xs b ls rt Root Visit H E field h tab key At;right.
destruct(Rows en site s xs b ls rt Root Visit H E)as(bs&tx&msg&fence&first&owns&Tables&Address).
set(call:=set_locals ls(dec_clock s))in*.
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B&T&_).
assert(Slot:YeLu call bs tx msg tab).
{ destruct field.
- destruct At as(G&Dom&Slot&_);rewrite B in G;injection G as<-.
exists bs,(block_rows++[YaF]),YaF;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- destruct At as(G&Dom&Slot&_);rewrite T in G;injection G as<-.
exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Address h tab key At)]]. }
destruct(Yfkm call bs tx msg fence first owns tab Tables Slot)as(top&r&Ptr&Fit&Id&Ready&_).
exists top,r;auto.
Qed.
End QbQ1.
Module QbQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe2 QX5 Q0c QXw QdF Qap QAa QG QQ QT QN QJ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai QaK Qdj QbX Qah Qaf QqG QNJ QNZ Qag Qcc QVv QCq Qab QZ QcR QbPj QZs.
Open Scope N_scope.
Import Qn4 QbPj QaA9 QbH QPW QaF QAl QCb Qe2 QaF6 Qau Qaz Qap QRQ Qi0 QbD QbY QjG QdL.
Example opening_arena_check:arena_check(Yqn YbQn(strlit "frame_new"))Yfv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy en=Yy prep ->Y8 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd9G start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(Yv9 _(YaD8 YbQn(strlit "frame_new")YbQo)Yfv opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaK;rewrite(f_equal snd Same:globals en=globals prep).
change(YaK(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
End QbQ2.
Module QoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe2 QX5 Q0c QXw QdF Qap QAa QG QQ QT QN QJ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai QaK Qdj QbX Qah Qaf QqG QNJ QNZ Qag Qcc QVv QCq Qab QZ QcR QbPj QZs.
Open Scope N_scope.
Import Qn4 QbPj QaA9 QbH QPW QaF QAl QCb Qe2 QaF6 Qau Qaz Qap QRQ Qi0 QbD QbY QjG QdL.
Example opening_arena_check:arena_check(Yqn YbQn(strlit "frame_new"))Yfv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preparation_depth_arenas {F}(start prep en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->Yy en=Yy prep ->Y8 en.
Proof.
intros M B U P Site Time Same.
destruct(Yd9G start prep(proj1 M)Site)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Initial.
pose proof(Yv9 _(YaD8 YbQn(strlit "frame_new")YbQo)Yfv opening_arena_check op z _(path_mapped _ _ _ _ M Open)Initial Run Logic.I)as Finish.
destruct Finish as(hp&fp&sp&Pointers&Place);exists hp,fp,sp;split;[|exact Place].
unfold YaK;rewrite(f_equal snd Same:globals en=globals prep).
change(YaK(Yl prep)hp fp sp);rewrite End;exact Pointers.
Qed.
Import Qej.
End QoH.
Module Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QU Qiy Qay QbI QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qy6 QzU QAE.
Import SourceSemantics.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad QWv.
Import extra.
Import finite_map alist.
Import QJ Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS.
Import Qmz Qcw Qae3 QZ1 QaJ Qix.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition Yg6U(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_release")
|_=>false end.
 
Definition Yg6V:=outside_names(map strlit["finish_child";"run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++QVO.YCB).
Example fp_family_table:forallb(YaG Yg6U Yg6V)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fp_dispatch_root:excludes_site Yg6U Yg6V YA=true.
Proof. vm_compute;reflexivity. Qed.
 
Definition alloc_site(p:prog 64):bool:=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "frame_mem_alloc")
|_=>false end.
Example alloc_site_checks:forallb(YaG alloc_site Yl4)(functions guestAst)=true/\
forallb(YaG alloc_site Yjn)(functions guestAst)=true/\
excludes_site alloc_site Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yg6W {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->alloc_site p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
destruct alloc_site_checks as(A&B&C).
apply(YkO alloc_site s u p lower A B).
- reflexivity.
- reflexivity.
- exact C.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Definition Y9V(floor:N)(gs:fmap mlstring(panSem.v 64)):=exists fp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\floor<=w2n fp.
Lemma Yg6X floor g h:FLOOKUP h(strlit "frame_mem_ptr")=FLOOKUP g(strlit "frame_mem_ptr") ->Y9V floor g ->Y9V floor h.
Proof. intros E(fp&Fp&L);exists fp;rewrite E;auto. Qed.
Lemma Yg6Y floor g h:(forall k,List.In k YIz ->FLOOKUP h k=FLOOKUP g k) ->Y9V floor g ->Y9V floor h.
Proof. intros Eq;apply Yg6X,Eq;right;left;reflexivity. Qed.
Section FrameFloor.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yh.
Hypothesis RootExcl:excludes_site Yg6U Yg6V root=true.
Hypothesis RootSafe:Yqq root.
Variable floor lower:N.
Hypothesis Arenas:forall p s args,reached root en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s.
Lemma Yg6Z(s:state 64 F)p f args:reached root en p s ->YN p f args ->f=strlit "mem_init" \/f=strlit "frame_mem_release" ->False.
Proof.
intros At Here Bad;pose proof(YaU Yg6U Yg6V fp_family_table root en p s Code RootExcl At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yg6U]in Good;rewrite(proj2(bool_decide_spec _)Bad)in Good;discriminate Good.
Qed.
Lemma Yg6a p s q u:reached root en p s ->YbLM p s q u ->YXT(Y9V floor)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YP _ _ Code _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yh f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLN in Ex;rewrite D in Ex;pose proof(Yb2K _ false Ex _ _ _ Run)as Exit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock t<=clock s-1)in Tk.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Yg6X floor(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YazA in All;rewrite D in All;rewrite forallb_forall in All.
assert(A:List.In(strlit "frame_mem_ptr")YIz)by(right;left;reflexivity).
exact(Yaz8 8 _ _(All _ A)(set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(Yg6Z s p _ args Site Here(or_introl eq_refl)).
- apply(Yg6X floor(globals s));[|exact Ord].
refine(Yv5 _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(Yg6X floor(globals s));[|exact Ord].
refine(Yv5 _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yd2 _ _ _ _ _ _ _ _ YzS Look)as(n&_&N& ->).
destruct(YyZ n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
apply(Yg6X floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- destruct(Yd2 _ _ _ _ _ _ _ _ Qay.release_lookup Look)as(w& -> &W& ->).
destruct(YaCt _ _ _ s t w v Look Run)as(G&_).
apply(Yg6X floor(globals s));[|exact Ord].
rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|reflexivity].
- assert(Dl:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Dl Look)as(n&_&Arg& ->).
destruct(Arenas p s args Site Here ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) & (O1&O2&O3&O4&O5&_)).
destruct(YdIK(set_locals ls(dec_clock s))t fp sp n v Cs Fp Sp O4 O5 Arg Run)as(_&_&G&Le&_).
destruct Ord as(fp0&F0&L0);change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in F0;rewrite Fp in F0;injection F0 as<-.
exists(Yab fp n);rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[split;[reflexivity|lia]|exfalso;exact(Ne eq_refl)].
- exfalso;exact(Yg6Z s p _ args Site Here(or_intror eq_refl)).
Qed.
Lemma Yg6b x:reached root en(fst x)(snd x) ->Yqq(fst x) ->YXT(Y9V floor)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLC YIz(Y9V floor)_ lower p s(YP _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Yg6Y;intros k In;apply Eq;exact In.
- intros q u Edge;destruct(YbLP p s q u Edge(YP _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YMs _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Yg6a _ _ _ _ Site Writer).
Qed.
Theorem Yg6c r t:evaluate(root,en)=(r,t) ->Y7z r ->lower<=clock t ->Y9V floor(globals en) ->Y9V floor(globals t).
Proof. intros Run Ok Low Init;exact(Yg6b(root,en)(reached_root _ _)RootSafe r t Run Ok Low Init). Qed.
End FrameFloor.
Example dispatch_directly_safe:Yqq YA.
Proof. intros k In;vm_compute;reflexivity. Qed.
 
Theorem Yg6d {F}(en t:state 64 F)floor lower r:code en=Yh ->
(forall p s args,reached YA en p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s) ->evaluate(YA,en)=(r,t) ->Y7z r ->lower<=clock t ->Y9V floor(globals en) ->Y9V floor(globals t).
Proof.
intros C Ar;exact(Yg6c YA en C fp_dispatch_root dispatch_directly_safe floor lower Ar r t).
Qed.
End Q4N.
Module QbQ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq Qdv QJE QVH QBF Q9t QUJ Qhr QcW Qv3 QdY QcJ Qe0 Qbn Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv.
Import QpL Qgk QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qaj Qgp QiW QnT QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qbh Qbg QwR QCT QDI QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QBt QGY Qgw QHk Qeg QmH QHc Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 QDl Qpi QRU Qak QGF Q14 Q2g Qad QVu QcM Qai Qao Qau Qcg QHF QOX QuG Q4h QAw Qkf QKF Qba Qct Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Q0t QCq QNC QbK QVv Qrv QaM Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y.
Import QdF Q0c QkD QkF QKv QmL Qw7 QbO Qct Qaj Qav Qgq QCq QbS Qh4 QbDl QT8 QVv.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QaZ Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qgd Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import Qad QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix QaJ Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau.
Import Qox Q4N Qpy Qcw QcM Qje.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yg6e {F}(start s:state 64 F):YbS start s ->YbS start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks&Buf&Ch).
destruct(YVs start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Banks|split;[exact Buf|exact Ch]]]]]].
Qed.
 
Import QGF.
 
End QbQ3.
Module QbQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq Qdv QJE QVH QBF Q9t QUJ Qhr QcW Qv3 QdY QcJ Qe0 Qbn Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv.
Import QpL Qgk QaZ QhO QcY Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj Qby Qcx QgQ Qaj Qgp QiW QnT QCz Qqi QtM QEK QDQ QCL Qae.
Import Qa2 QcZ Qo1 Qkl Qbh Qbg QwR QCT QDI QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QBt QGY Qgw QHk Qeg QmH QHc Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 QDl Qpi QRU Qak QGF Q14 Q2g Qad QVu QcM Qai Qao Qau Qcg QHF QOX QuG Q4h QAw Qkf QKF Qba Qct Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Q0t QCq QNC QbK QVv Qrv QaM Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y.
Import QdF Q0c QkD QkF QKv QmL Qw7 QbO Qct Qaj Qav Qgq QCq QbS Qh4 QbDl QT8 QVv.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QaZ Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qgd Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import Qad QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix QaJ Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qpy Qcw QcM Qje QGF QkF QSD QtV Qj2 QSg QJ9 QxD QHL Qwk Qm9 QKv QTR QNC QbK QCq QVi Qlr QEN QC2 QPT Qe7 Qby Qcx.
Import Base.
Import QkF QdF QmL QG Qai Qw7 Qaj Qav QQ QT QN.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import QNR QCx QxX QtV Qkx QqJ QI8 Qtm.
Import QbQ3 QxD QKv QCq QVi QC5 QAa QVv Qj2.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma Yg6f {F}(start s t:state 64 F):YbS start s ->evaluate(YU,s)=(None,t) ->
(forall ev rec,Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdA s t ev rec) ->
(forall ev,YF t ev ->Yad t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YbS start t.
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Run Obs BufT Mono.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Obs ev rec Live Fr Gap)as(Next&Keep).
destruct(YVs start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFy s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt;pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yg18 s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Lemma Yg6g {F}(s t:state 64 F)j:YbP s t j ->Yq2 s t j.
Proof. intro C;unfold Yq2,YfVY,YfVX,QVi.after_mload_cases,YfUd;repeat split;left;exact C. Qed.
 
Theorem Yg6h input ctxt s0 k x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU(dec_clock x) ->mapped(dec_clock x) ->YbS start(dec_clock x) ->Y8(dec_clock x) ->evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->
(forall ev,YF y ev ->Yad y ev) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->YfFt(dec_clock x)y j ->
(Yq2(dec_clock x)y j ->YbS start y) ->YbS start y.
Proof.
intros D start Iter M Bh Arena Run W P1 P2 Un Res.
set(s:=dec_clock x)in*.
assert(T:(forall ev rec,Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdA s y ev rec) ->YbS start y)by(intros O;exact(Yg6f start s y Bh Run O P1 P2)).
destruct(classic(YfLj s y j))as[AJ|NJ].
2:{ apply T;intros ev rec L Fr Gap;destruct(YfLk s y ev rec j M Fr Gap L Run W Un)as[A|B];[contradiction|exact B]. }
destruct(classic(YbP s y j))as[Cl|NC];[exact(Res(Yg6g s y j Cl))|].
destruct(classic(YfUc s))as[Af|NAf].
{ apply T;intros ev rec L Fr Gap;destruct(YfUe input ctxt s0 k s y ev rec j D Iter M Fr Gap L Run W Af)as[C|B];[contradiction|exact B]. }
assert(A1:YfUd s y j)by(right;exact(conj AJ NAf)).
destruct(classic(YfUg s))as[PM|NPM].
{ apply T;intros ev rec L Fr Gap;exact(YfUh s y ev rec j M Fr Gap L Run W NC Arena PM). }
assert(NMF:~YfUf s).
{ intro MF;apply NPM;apply(YfVP s);[|exact MF].
exact(YdeS(dec_clock s)s eq_refl(proj2(Yg1D start s Bh))). }
destruct(classic(YfVW s))as[PB|NPB].
{ apply T;intros ev rec L Fr Gap;exact(YfVV false s y ev rec j M Fr Gap L Run W NC Arena PB). }
destruct(classic(Y8g true s))as[PW|NPW].
{ apply T;intros ev rec L Fr Gap;exact(YfVV true s y ev rec j M Fr Gap L Run W NC Arena PW). }
destruct(classic(Yg4B s))as[SF|NSF].
{ apply T;intros ev rec L Fr Gap;exact(Yg4C s y ev rec j M Fr Gap L Run W NC Arena SF). }
apply Res;split;[split;[split;[split;[exact A1|right;exact NMF]|right;exact NPB]|right;exact NPW]|right;exact NSF].
Qed.
 
Import Qnk.
 
End QbQ4.
Module BBPc.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QaZ Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qgd Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import Qad QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix QaJ Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QCx QxX QtV Qkx QqJ QI8 Qtm QbQ3 QxD QKv QCq QVi QC5 QAa QVv Qj2.
Import QbQ4 Qpy Qnk.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem Yg6i {F} root(start s t:state 64 F):panSem.code s=Yh ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybu mid/\evaluate(YfX,Ya0 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybu,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybk(Ya0 s)pc in eval s(Ya9(strlit "ev")0)=Some pc/\reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjN s u pc).
Proof.
intros C At E;destruct(YbMR _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya3 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfX(Ya0 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMS _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaL YI YA(Ybk(Ya0 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahR(Ybk(Ya0 s)pc)u n C Call N);unfold Ybk,Ya0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaL YI Ybu last)as(j&J);destruct(YahQ _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Pc|auto].
Qed.
Theorem Yg6j input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~Yq2(dec_clock x)y j ->
~(YdeR a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YF3 a ->YF3 u) ->
(Yq2(dec_clock x)y j ->YbS start y) ->YbS start y.
Proof.
intros D start U P At Past On Run Cut Bx W OtherB ShortRes.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(Yq2(dec_clock x)y j))as[AS|NAS];[exact(ShortRes AS)|].
assert(NC:~YbP(dec_clock x)y j)by(intro C;exact(NAS(Yg6g _ _ _ C))).
destruct(Yg6i _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaL YI Ybu mid)as(j' &J').
apply(YBJ(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P1:forall ev,YF y ev ->Yad y ev).
{ assert(Live:YF3(dec_clock x))by exact(proj2(Yg1D start x Bx)).
assert(Cu0:lower<=clock u)by(subst y;exact Cut).
assert(By:YF3 y).
{ subst y;set(a:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof(YdeS(dec_clock x)a eq_refl Live)as La.
destruct(YSh a u Body)as(op&Fetch);apply(YdeS u);[reflexivity|].
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(classic(YdeR a op))as[C|Bad];[exact(YdeT a u op C Fetch Ma La Body)|].
destruct(classic(95<=w2n op<=127 \/144<=w2n op<=159))as[Rg|OtherByte];[|exact(OtherB pc u op Pc Site Body eq_refl Fetch NAS ltac:(tauto)La)].
destruct La as(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeP a u ev rec(w2w op)Fetch Ma Fr Gap Stack);[|exact Body].
intros z r Call Flow;destruct Rg as[Pu|Sw].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
exact(Ydeb(w2n op)(YaZ a(w2w op))z ev rec hp r Pu eq_refl Ma Fr Hp Hi(YNv a _ ev rec eq_refl Stack)Call Flow).
- exact(YdeY(w2n op)(YaZ a(w2w op))z ev rec r Sw eq_refl Ma Fr(YNv a _ ev rec eq_refl Stack)Call Flow). }
intros ev Ev;destruct By as(ev' &rec' &_&_& (Sy&Bf)).
unfold YF in Ev;pose proof(proj1 Sy)as Ev';unfold YF in Ev';rewrite Ev in Ev';injection Ev' as<-;exact Bf. }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y9V(w2n fp)(globals(Ybk(Ya0(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybk(Ya0(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6d _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
exact(Yg1C start(dec_clock x)y j Mi(Yg6e start x Bx)Arena Run W P1 P2(fun Un=>Yg6h input ctxt s0 k x y j D Inside Mi(Yg6e start x Bx)Arena Run W P1 P2 Un(fun AS=>False_rect _(NAS AS)))).
Qed.
 
Definition Yg6k {F}(start:state 64 F)lower:=
(forall head x y j pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~Yq2(dec_clock x)y j ->
~(YdeR a op \/95<=w2n op<=127 \/144<=w2n op<=159) ->YF3 a ->YF3 u) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
Theorem Yg6l input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg6k start lower ->Yg1F start lower.
Proof.
intros D start U P(OtherB&Short)head x y j At Past On Run Next Cut Bx W.
exact(Yg6j input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W(fun pc u op=>OtherB head x y j pc u op At Past On Run Next Cut Bx W)(Short head x y j At Past On Run Next Cut Bx W)).
Qed.
End BBPc.
Module Qr9.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma Yg6m(op:word 8):Yp9(w2n op)=true ->
~(YwC YcH 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159) ->w2n op=231 \/w2n op=232.
Proof.
intros C Not;unfold Yp9 in C;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;[left|right];exact A.
- exfalso;apply Not;unfold YdDU in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;lia.
+unfold YdCk in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.
 
Lemma Yg6n {F}(s y:state 64 F)j pc(op:word 8):eval s(Ya9(strlit "ev")0)=Some pc ->eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w op)) ->~Yq2 s y j ->
~(YdeR(Ybk(Ya0 s)pc)op \/95<=w2n op<=127 \/144<=w2n op<=159) ->
(w2n op=231 \/w2n op=232) \/(w2n op=86 \/w2n op=87) \/YfUc s \/YfUf s \/YfVW s \/Y8g true s \/Yg4B s.
Proof.
intros Pc Fetch NAS NB.
destruct(classic(YfUc s))as[A|NA];[right;right;left;exact A|].
destruct(classic(YfUf s))as[Mf|NMf];[right;right;right;left;exact Mf|].
destruct(classic(YfVW s))as[Pb|NPb];[right;right;right;right;left;exact Pb|].
destruct(classic(Y8g true s))as[Pw|NPw];[right;right;right;right;right;left;exact Pw|].
destruct(classic(Yg4B s))as[Sf|NSf];[right;right;right;right;right;right;exact Sf|].
assert(NAJ:~YfLj s y j).
{ intro AJ;apply NAS;split;[split;[split;[split;[right;exact(conj AJ NA)|right;exact NMf]|right;exact NPb]|right;exact NPw]|right;exact NSf]. }
destruct(Yp9(w2n op))eqn:E.
- left;apply(Yg6m op E);intros[S|R];apply NB;[left;left;exact S|right;exact R].
- right;left;destruct(N.eq_dec(w2n op)86)as[->|N86];[left;reflexivity|].
destruct(N.eq_dec(w2n op)87)as[->|N87];[right;reflexivity|].
exfalso;apply NAJ;right;exists pc,op;auto.
Qed.
Import QT8 QCq Qcw QcM.
 
Definition Yg6o {F}(start:state 64 F)lower(C:state 64 F->word 8->Prop):=forall head x y j pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->~Yq2(dec_clock x)y j ->C(dec_clock x)op ->YF3 a ->YF3 u.
Definition Yg6p {F}(start:state 64 F)lower:=Yg6o start lower(fun _ op=>w2n op=231 \/w2n op=232) /\Yg6o start lower(fun _ op=>w2n op=86 \/w2n op=87) /\
Yg6o start lower(fun s _=>YfUc s) /\Yg6o start lower(fun s _=>YfVW s) /\
Yg6o start lower(fun s _=>Y8g true s) /\Yg6o start lower(fun s _=>Yg4B s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
 
Theorem Yg6q input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg6p start lower ->Yg6k start lower.
Proof.
intros D start U P(Ext&Jmp&Ari&Byt&Wid&Sho&Short);split;[|exact Short].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS NB La.
destruct(Yg6n(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- exact(Ext head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS E La).
- exact(Jmp head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La).
- exact(Ari head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfVO a u(path_mapped _ _ _ _ M Site)Arena F81 Body La).
- exact(Byt head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Wid head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- exact(Sho head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La).
Qed.
 
End Qr9.
Module QbQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QiX Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QadD QadE QadF QdN QVq Qbw Qax QaAB QbU Q51 QWe Qar0 QEL QoF Qj2 QYO Qbe Qc8 QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QNR QCx QxX Qkx QqJ QI8 Qtm Qj2 QtV Q51 QdE QQR QSA Qce QmH QdV Qxb Qqn QVr QVA QSJ QVI QSC Qrk QAF QBe Qi1 Qjo QpS Qa8 Qd5 Qbl QPz Qqy Qt2 Qqe QBq Qad6 QGE Qgk QwS Q5S QSf QfQ QiJ Qkk QOd Qs5 QbO QEL QoF Qdv Qki QDA QG1 QbCO QSD QkJ.
Local Opaque Yh guestAst evaluate dispatcher.
Open Scope N_scope.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx Qeh QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qnz QlM QbK Qce Qgv Qpi Qd3 QDl QGF QtV QT8.
 
Lemma Yg6r {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcH f=true ->YN site f args ->YcF stmt s(fun x=>YiQ x ev rec)site f args.
Proof.
intros M Fr;set(P:=fun x:state 64 F=>YiQ x ev rec).
intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YdAO ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YBf f Check))as K.
exact(Ybx key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybh z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Ygu z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya5;tauto|exact Buf]).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(YdAi x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Yddp x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Yddq(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yem x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YDe x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Yddr(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yem x _ ev eq_refl Gx)).
Qed.
 
Theorem Yg6s {F} conditional(s t:state 64 F)ev rec r:mapped s ->YH ev ->YiQ s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->YiQ t ev rec.
Proof.
intros M Fr Live Run Flow.
set(P:=fun x:state 64 F=>YiQ x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YsA x y ev rec Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yd0(jump_body conditional)s P(jump_body conditional)).
{ refine(YdDZ(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as((Ev&Cur&Empty&St) &Buf).
assert(A:eval x(Yfs(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdC x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdDX jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YLG _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i Hi;apply Keep;right;rewrite !Off by lia;lia).
split.
*split;[unfold YF in*;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybh in*;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&B8&B16&B232&Rest);exists base,sp,cap,fp,top.
rewrite(Fields 8)by lia;rewrite(Fields 16)by lia;rewrite(Fields 232)by lia;rewrite Gl;tauto.
*apply(YiV x y ev);[rewrite Gl;reflexivity|intros i I;apply Fields;unfold YmO in I;lia|exact Buf].
+intros x res y At L E Good;exact(Ysz q x y ev rec 2 res Old(path_mapped _ _ _ _ M At)Fr L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbV 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(YsA x z ev rec Eq L).
+exact(Yo1(jump_body conditional)s P T YcH(Yg6r(jump_body conditional)s ev rec M Fr)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
 
Theorem Yg6t {F} conditional(s t:state 64 F):mapped s ->eval s Yaq=Some(ValWord(n2w(YFy conditional))) ->evaluate(YA,s)=(None,t) ->YF3 s ->YF3 t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeP s t ev rec(n2w(YFy conditional))Fetch M Fr Gap L);[|exact Call].
set(en:=YaZ s(n2w(YFy conditional)));intros z r Run Good.
destruct(Ye3q conditional)as(Route&Look).
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r Route Look eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Yg6s conditional(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Body);destruct o as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QbQ5.
Module BBJump.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg6u {F}(start:state 64 F)lower:=Yg6o start lower(fun _ op=>w2n op=231 \/w2n op=232) /\
Yg6o start lower(fun s _=>YfUc s) /\Yg6o start lower(fun s _=>YfVW s) /\
Yg6o start lower(fun s _=>Y8g true s) /\Yg6o start lower(fun s _=>Yg4B s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
Theorem residuals5_of_6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg6u start lower ->Yg6p start lower.
Proof.
intros D start U P(Ext&Ari&Byt&Wid&Sho&Short).
split;[exact Ext|split;[|exact(conj Ari(conj Byt(conj Wid(conj Sho Short))))]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Jm La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Jm as[E|E];rewrite E in Fetch.
- exact(Yg6t false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg6t true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
 
End BBJump.
Module QbQ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QNR QCx QxX QtV Qkx QqJ QI8 Qtm Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import Qkx QqJ QaZ QadA QajO QQV QGF Q9V QaY Qbc Qad8 QdV QDl Qpi Qd3 QbK Qka QdZ Qce Qac Qah QQ QG Qbe Qaf QT QN Qap QZ QY QbD QaF QdH Qbn QaU QeF Qe0 Qei QbZ QU Qam QJ Qsk Qaqo Qaqr Qaqq Qaqx Qaqt Qaqw Qaqv Qaqu Qaqs Qaqp Q6l QIA Qbk Qfe QaJ QGX Qacs QdA Qak QiX QaC QcY Qao QFH QbB Qaqz Qbl.
Import extra.
Import QQ QG QaU Qah Qar1 Q51 QWe QMT Qce QoF Qgd QxX.
Import Qj2 QajO Q14 Qpi Qd3 QDl QGF QbAE QCx QtV Qaqo.
 
Lemma Yg6v {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YiQ s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->YiQ t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yi guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yi guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yi guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YNv u(set_locals(locals s)u)ev rec eq_refl).
exact(YdeV en u ev rec i j sp v M Fr eq_refl eq_refl Height FitsI FitsJ(YNv s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yi guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
 
Theorem Yg6w {F} exchange(s t:state 64 F):mapped s ->eval s Yaq=Some(ValWord(n2w(YKO exchange))) ->evaluate(YA,s)=(None,t) ->YF3 s ->YF3 t.
Proof.
intros M Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeP s t ev rec(n2w(YKO exchange))Fetch M Fr Gap L);[|exact Call].
set(en:=YaZ s(n2w(YKO exchange)));intros z r Run Good.
destruct(Ye3x exchange)as(Route&Look).
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r Route Look eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow.
assert(Pos:forall(x u:state 64 F)a b i j sp r0,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YiQ x ev rec ->evaluate(Ye2o a b,x)=(r0,u) ->YaX r0 ->YiQ u ev rec)by(intros x u a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl;exact(Yg6v x u ev rec a b i j sp r0 Mx Fx A B H Li Lj Lx E Fl)).
assert(Ck:forall stmt(x u:state 64 F)fuel r0,Yeh(effect_function YcH fuel)stmt=true ->mapped x ->YH ev ->YiQ x ev rec ->evaluate(stmt,x)=(r0,u) ->YaX r0 ->YiQ u ev rec)by(intros stmt x u fuel r0 C Mx Fx Lx E Fw;exact(Ysz stmt x u ev rec fuel r0 C Mx Fx Lx E Fw)).
assert(St:forall x:state 64 F,YiQ x ev rec ->Ya5 x ev rec)by(intros x Bx;exact(proj1 Bx)).
assert(Dt:forall x u:state 64 F,Yy u=Yy x ->memaddrs u=memaddrs x ->YiQ x ev rec ->YiQ u ev rec)by(intros x u E _;exact(YsA x u ev rec E)).
assert(Le:YiQ(set_locals FEMPTY(dec_clock en))ev rec)by exact(YNv s _ ev rec eq_refl L).
destruct exchange.
- exact(YfBC ev rec(fun x=>YiQ x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
- exact(YfBB ev rec(fun x=>YiQ x ev rec)St Dt Ck Pos(set_locals FEMPTY(dec_clock en))y o M Fr Le Body Flow).
Qed.
End QbQ6.
Module BBSwap.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg6x {F}(start:state 64 F)lower:=Yg6o start lower(fun s _=>YfUc s) /\Yg6o start lower(fun s _=>YfVW s) /\
Yg6o start lower(fun s _=>Y8g true s) /\Yg6o start lower(fun s _=>Yg4B s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
Theorem residuals6_of_7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg6x start lower ->Yg6u start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ex La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
- exact(Yg6w false a u(path_mapped _ _ _ _ M Site)Fetch Body La).
- exact(Yg6w true a u(path_mapped _ _ _ _ M Site)Fetch Body La).
Qed.
 
End BBSwap.
Module QbQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QHF QOX QNR QCx QxX Qkx QqJ QI8 Qtm QtV Q51 QHL Qil Qwk QbCW Quh QCS QJ9 QbCj Qnz QI0 QI2 QIA QKT QqK QdA QKl Qa5 QlM QEL QoF Qce Qwt QadH Qxk Q7B Qav Qaj QdK QjC QrB Q9N QB2 Qf9 Qa8.
Import QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QQ5 QbCR QbCO FrameIterationWork Qgd.
Import Qt2 Qqy Qgq QLg Qj2 QdN QadG QeF Qe0 QbCV.
Import QJb QbCi QbCh QbBg QhC SiteTracker Qmo Qah Qbw.
Import Qbu QdH QJw QjU Qio QIT QdZ QaL QaC Qbb.
Import asm.
Import lemmas.
Import QdV QdE Qacs QadD QadE QadF QdN QVq Qbw Qax QaAB QbU Q51 QWe Qar0 QEL Qce QoF Qt2 Qqy Qgq Qrk Qqn QYO Qbe Qc8 QbCT QbCU Qaj Qav Qb0 QFm QAw Qct Qh4 QAF Qzh QuG QbV QkF QSD QtV Qj2 QJ9 QHL Qwk Qm9 QxD Qa8 Qf9 QbCO QSg QKv.
Import QbQ5 QbQ6 Qpi Qd3 QDl QGF Q9N.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yg6y {F}(s t:state 64 F)ev rec:YH ev ->globals t=globals s ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YiQ s ev rec ->YiQ t ev rec.
Proof.
intros Fr G Keep((V&Cur&Empty&Stack) &Buf).
pose proof(YFR s t ev Fr Keep)as Fields.
split.
- unfold Ya5,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- apply(YiV s t ev);[rewrite G;reflexivity|intros i I;apply Fields;unfold YmO in I;lia|exact Buf].
Qed.
Lemma Yg6z {F} root(start:state 64 F)ev rec fuel p:mapped start ->YH ev ->Yeh(effect_function YcH fuel)p=true ->Yd0 root start(fun x=>YiQ x ev rec)p.
Proof. intros M Fr Ch x r y At L E Fl;exact(Ysz p x y ev rec fuel r Ch(path_mapped _ _ _ _ M At)Fr L E Fl). Qed.
Lemma Yg70 input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->Yd0 QG.entry_call start(fun x=>YiQ x ev rec)(Yi guestFn_op_tload).
Proof.
intros D start Fr;set(P:=fun x=>YiQ x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply YbMf;[exact(fun s t=>YsA s t ev rec)| |].
- apply(Yg6r _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMc.
+apply(Yg6z _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfNT input ctxt s0 k P D(fun x y=>YsA x y ev rec)_ _).
*intros x y(G&H);exact(Yg6y x y ev rec Fr G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yg6r _ x ev rec Mx Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity|exact Here].
Qed.
Lemma Yg71 input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->Yd0 QG.entry_call start(fun x=>YiQ x ev rec)(Yi guestFn_op_calldataload).
Proof.
intros D start Fr;set(P:=fun x=>YiQ x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply YbMf;[exact(fun s t=>YsA s t ev rec)| |].
- apply(Yg6r _ start ev rec M Fr);[vm_compute;reflexivity|split;reflexivity].
- apply YbMc.
+apply(Yg6z _ start ev rec 2 _ M Fr);vm_compute;reflexivity.
+refine(YfMV input ctxt s0 k P D(fun x y=>YsA x y ev rec) (fun x y G H=>Yg6y x y ev rec Fr G H)_).
intros u z r Mu Seen Push Good;refine(Ysz YdDf u z ev rec 2 r _ Mu Fr Seen Push _);[vm_compute;reflexivity|].
destruct r;exact Good||contradiction.
Qed.
Theorem Yg72 input ctxt s0 k s t ev rec(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,YfU op dispatcher=Some(cost,Some(Ykj f))) ->FLOOKUP Yh f=Some([],(body,One)) ->Yd0 QG.entry_call start(fun x=>YiQ x ev rec)body ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiQ s ev rec ->evaluate(YA,s)=(None,t) ->YiQ t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaZ s op).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(YdeP s t ev rec op Fetch M Fr Gap Live);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(YNv s _ ev rec eq_refl Live)Body);destruct o;exact Flow||contradiction.
Qed.
Theorem Yg73 input ctxt s0 k s z ev rec op r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->Y0b op=true ->Ya s(strlit "op")op ->YH ev ->YiQ s ev rec ->evaluate(dispatcher,s)=(r,z) ->Yaf r ->YiQ z ev rec.
Proof.
intros D start At Check Arg Fr Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>YiQ x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YsA x y ev rec Eq)).
refine(YdAM dispatcher s P T YfMO _ Ms 5 op s z r Check Arg(reached_root _ _)Live Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- exact(Yg6r dispatcher s ev rec Ms Fr site f args Eff Here).
- exact(YfMN input ctxt s0 k dispatcher s P D At(fun x y G H=>Yg6y x y ev rec Fr G H)site f args Ws Here).
Qed.
 
Theorem Yg74 input ctxt s0 k s t(b:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(w2w b)) ->In(w2n b)YfUb ->mapped s ->evaluate(YA,s)=(None,t) ->YF3 s ->YF3 t.
Proof.
intros D start Root Fetch Member M Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Member as[B|[B|Arith]].
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct tload_nullary_route as(R&Fn).
exact(Yg72 input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg70 input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- change(eval s Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
destruct calldata_nullary_route as(R&Fn).
exact(Yg72 input ctxt s0 k s t ev rec _ _ _ D R Fn(Yg71 input ctxt s0 k ev rec D Fr)Root Fetch M Fr Gap L Call).
- assert(C:Y0b(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Reach.
apply(YdeP s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Call].
intros z r Run Good;exact(Yg73 input ctxt s0 k _ z ev rec(w2w b)r D Reach C eq_refl Fr(YNv s _ ev rec eq_refl L)Run Good).
Qed.
End QbQ7.
Module Qsl.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg75 {F}(start:state 64 F)lower:=Yg6o start lower(fun s _=>YfVW s) /\
Yg6o start lower(fun s _=>Y8g true s) /\Yg6o start lower(fun s _=>Yg4B s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
Theorem residuals7_of_8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg75 start lower ->Yg6x start lower.
Proof.
intros D start U P Rest;split;[|exact Rest].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Ar La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg74 input ctxt s0 k a u b D Site Fb Member(path_mapped _ _ _ _ M Site)Body La).
Qed.
 
End Qsl.
Module QbQ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qnz QlM QdE QQR QSA Qce QdN Qbe Qas QdV QYO QnW QakM Qyh QP7 QpY Qa8 Qxd QdZ Qb3z Qkx QqJ QRZ Qk9 QhN Qfq QEL QWe QMT QoF QoG QkP.
Import Qd5 QEh QeU QjV.
Import QbPU Qj2 Qgq Qh5 Qqy Qrk Qb0 QVI Qqn Qby Qwk FrameIterationWork QcW QbZ QCq QC5 Qbx.
Import Q8I Qb47 QiR QbQ5 Qpi Qd3 QDl QGF.
 
Lemma Yg76 {F}(s:state 64 F)ev rec site f args cost p ls rt r z:YrO f=Some cost ->mapped s ->YH ev ->YN site f args ->YiQ s ev rec ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->YiQ z ev rec.
Proof.
intros Price M Fr Here L Entry Run Good;pose proof Entry as(vs&Args&Look&_).
unfold YrO in Price.
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
exact(Yg6r site s ev rec M Fr site(strlit "stack_pop")args ltac:(vm_compute;reflexivity)Here s p ls rt r z(reached_root _ _)L Entry Run Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as((Ev&_) &_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;rewrite(proj1 M)in Look;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
assert(Fit:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(YwL en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&Words).
assert(Keep:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Words;left;rewrite Yq by lia;lia).
destruct L as((V&Cur&Empty&St) &Buf);split.
+unfold Ya5,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct St as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Keep by lia;now rewrite G.
+apply(YiV s z ev);[rewrite G;reflexivity|intros i I;apply Keep;unfold YmO in I;lia|exact Buf].
Qed.
 
Theorem Yg77 {F}(s t:state 64 F)(b:word 8):mapped s ->Yrz s b ->eval s Yaq=Some(ValWord(w2w b)) ->evaluate(YA,s)=(None,t) ->YF3 s ->YF3 t.
Proof.
intros M(ev' &Act&Short)Fetch Run(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
pose proof L as((V&_) &_);unfold YF in Act,V;rewrite V in Act;injection Act as<-.
apply(YdeP s t ev rec(w2w b)Fetch M Fr Gap L);[|exact Run].
intros z r Step Flow.
assert(Calls:forall site(x:state 64 F)f args cost,YrO f=Some cost ->mapped x ->YH ev ->YN site f args ->forall p ls rt r0 y,YiQ x ev rec ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r0,y) ->Yaf r0 ->YiQ y ev rec)by(intros site x f args cost Price Mx Fx Here p ls rt r0 y Lx Entry Call Good;exact(Yg76 x ev rec site f args cost p ls rt r0 y Price Mx Fx Here Lx Entry Call Good)).
exact(Yesl ev rec(fun x=>YiQ x ev rec)(fun x H=>proj1 H)(fun x y E=>YsA x y ev rec E)Calls(YaZ s(w2w b))z(w2w b)r Short eq_refl M Fr(YNv s _ ev rec eq_refl L)Step Flow).
Qed.
End QbQ8.
Module Qsm.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg78 {F}(start:state 64 F)lower:=Yg6o start lower(fun s _=>YfVW s) /\Yg6o start lower(fun s _=>Y8g true s) /\
(forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y).
Theorem Yg79 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg78 start lower ->Yg75 start lower.
Proof.
intros D start U P(Byt&Wid&Short);split;[exact Byt|split;[exact Wid|split;[|exact Short]]].
intros head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Sf La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Yrz a b)by(exists ev';exact(conj Act Cell)).
exact(Yg77 a u b(path_mapped _ _ _ _ M Site)Sa Fb Body La).
Qed.
 
End Qsm.
Module QbQ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX.
Local Opaque Yh guestAst evaluate dispatcher.
Import QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qkf Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau Qba.
Import SourceSemantics.
Import QFm QAw Qct Qh4 QAF Qzh QuG QbV QkF QSD QtV Qj2 QSg QJ9 QxD QHL Qwk Qm9.
Import QKv QTR QNC QbK QCq QVi Qlr QC2 QPT Qe7 Qby Qcx.
Import QC5 QEN QGF Qpi.
 
Theorem Yg7A {F} wide(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(Y5V wide))) ->mapped s ->Y8 s ->Yaz s ev rec ->Yad s ev/\YKC(memory s)ev=true ->evaluate(YA,s)=(None,t) ->YF3 s ->YF3 t.
Proof.
intros Fetch M Arena L(Buf&Check)Call(ev' &rec' &Fr&Gap& (St' &_)).
pose proof L as((V&Cur&_) &_);destruct St' as(V' &Cur' &_).
unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
apply andb_true_iff in Check as(Al&Low).
assert(Aligned:Ydw s ev)by(exists(Yaa(memory s)ev 32);split;[apply Ybp|now apply N.eqb_eq]).
assert(Safe:YfO6 wide s(Yaa(memory s)ev 32)(Yaa(memory s)ev 64))by(left;now apply N.ltb_lt).
destruct(YfVT wide s ev rec Fr(proj1 L)Buf Aligned Safe)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfOc wide s t ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as((Lt&_) &Bt).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Lt)|exact Bt]]].
Qed.
End QbQ9.
Module Qso.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR.
Import Qsm QbQ9 QC5.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg7B {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->Yq2(dec_clock x)y j ->YbS start y.
Lemma Yg7C input ctxt s0 k lower wide:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg6o start lower(fun s _=>Y8g wide s).
Proof.
intros D start U P head x y j pc u op a At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct Pw as((pc' &Pc' &Fs) &Fields);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct Bx as(ev&rec&tail&root&stack&L&_).
exact(Yg7A wide a u ev rec Fs(path_mapped _ _ _ _ M Site)Arena(Yep x a ev rec eq_refl L)(Fields ev(proj1(proj1 L)))Body La).
Qed.
Theorem Yg7D input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg7B start lower ->Yg78 start lower.
Proof.
intros D start U P Short;split;[exact(Yg7C input ctxt s0 k lower false D U P)|split;[exact(Yg7C input ctxt s0 k lower true D U P)|exact Short]].
Qed.
 
End Qso.
Module Qrz.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR Qsm QbQ9 QC5.
Import Qso BBPc.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yg7E {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->YbP(dec_clock x)y j ->YbS start y.
Definition Yg7F {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->YbS start y.
Definition Yg7G {F}(start:state 64 F)lower:=Yg7E start lower/\Yg7F start lower.
Theorem Yg7H input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg7G start lower ->Yg7B start lower.
Proof.
intros D start U P(Clean&Disp)head x y j At Past On Run Next Cut Bx W AS.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C1.
pose proof(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)as C2.
assert(M:mapped start)by(split;[exact C1|exact C2]).
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
destruct(Qcg.YeL x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(classic(YbP(dec_clock x)y j))as[Cln|NC];[exact(Clean head x y j At Past On Run Next Cut Bx W Cln)|].
destruct(Yg6i _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(pc&u&Pc&Site&Body&Ey)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done&Fm&FinRun& ->).
destruct(YaL YI Ybu mid)as(j' &J').
apply(YBJ(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
pose proof(Ymp start x Yb7 lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(subst y;exact Cut).
assert(Init:Y9V(w2n fp)(globals(Ybk(Ya0(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybk(Ya0(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Here Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6W start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6d _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
subst y;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
destruct(YSh(Ybk(Ya0(dec_clock x))pc)u Body)as(op&Fetch).
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC Pc Site Body Ey Fetch P2 Arena).
Qed.
 
End Qrz.
Module QbQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QEL QoF Qce Qwt QadH.
Import SourceSemantics.
Import Qxk Q7B QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QeF Qe0 QbCV.
Import QGX Qnz Qzq Qrg Qw4 Qxb QbG Qd2 Qcc QnZ QBs QbY QHE QcW QNk QBe Qkf QbO Qgx QJg QLg QkD Qfa Qcw Qai QcM Qbx QG Qav Qa1 Qaj Qcg Qba QHF QOX QNR QCx QxX QqJ QI8 Qtm Q51 QHL Qil Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QbCl QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo3 QQd.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2 QbBV.
Import Q93 QG QT QN QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QeF Qap QZ Qab Qpy FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL Qc8 Qch Qsa Qai.
Import QbBo QTY QbBr Qaj Qav QcO QQ QbBs Qmp QbBu QbBy QbBz QbC0 QbC2 Qh7 QOI QbK QbC1 Qau Qk5 Qby QbC3 QbC5 QbC6 Qo3 QaU Qbu Qao Q3W QyR QbBt Qd3 QbC7.
Import QbC8 QDl Qpi Qbe QlM Qki QiX QkX QdZ Qa2 Qka ProtectedGlobal QbD.
Import QnC QbCg QiC QbC4 QbC9 QbCZ Qar5 Qar6 Qar8 Q69 QM1 QbCJ Qih QlJ Qye QVc QC2 Qi2.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yg7I {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yh ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcF(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YfP6 x z ev ->P x ->P z) ->P e ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(output_body rev,e)=(o,y) ->YaX o ->P y/\Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjb e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YCx e x z ev rec D Bx))).
assert(ObsOut:forall a,YMU ev rec a ->forall i,List.In i YQM ->YlI(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold YlI;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfP6 x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfPB x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfPC x z ev Fr K Bf)|exact(YfPD x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine((YAp(output_body rev)e Q T _(Yo1 _ _ Q T YfPH _ M 5)M YfKi _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPH in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfPI x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfPI x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfKl _ Mark)as(i&Off& ->).
destruct(YfKu e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YQM)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
Import QDl Qpi Qd3 QC2.
 
Lemma Yg7J {F}(start e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yh ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(output_body rev,e)=(o,y) ->YaX o ->Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Be Ae Run Flow.
refine(proj2(Yg7I start e y rev ev rec(fun _=>True)o Cs Root M Fr Gap _ _ _ _ Logic.I Se Be Ae Run Flow));repeat intro;exact Logic.I.
Qed.
 
Theorem Yg7K input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w(YK7 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;split;[exact(YfPT input ctxt s0 k s t rev ev rec D Root Fetch M Fr Gap Sx Buf Arena Call)|].
set(en:=YaZ s(n2w(YK7 rev))).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeP s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfKm rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg7J start(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQA.
Module Qqm.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR Qsm QbQ9 QC5.
Import Qso BBPc.
Import Qrz QbQA QiC.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma Yg7L {F}(start x y u:state 64 F)pc:YbS start x ->evaluate(YU,dec_clock x)=(None,y) ->y=YjN(dec_clock x)u pc ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(forall ev rec,Yaz(Ybk(Ya0(dec_clock x))pc)ev rec ->Yad(Ybk(Ya0(dec_clock x))pc)ev ->YH ev ->w2n rec+104<=w2n ev ->YdA(Ybk(Ya0(dec_clock x))pc)u ev rec/\Yad u ev) ->YbS start y.
Proof.
intros Bx Run Ey P2 Loc.
pose proof Bx as(ev0&rec0&tail&root&stack&L0&_&_&_&_&Buf0&_).
pose proof L0 as((V0&Cur0&_) &_& (e&c&E&C&Fe&Low&G&_)).
pose proof(eq_trans(eq_sym E)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cur0)as Q;injection Q as ->.
destruct(Loc ev0 rec0 L0 Buf0 Fe G)as(Bk&Bu).
apply(Yg6f start(dec_clock x)y(Yg6e start x Bx)Run).
- intros ev rec L Fr Gap;pose proof L as((V&Cu&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym Cu)Cur0)as Q;injection Q as ->.
subst y;exact Bk.
- intros ev Act;subst y;pose proof Bk as(((Vu&_) &_) &_).
pose proof(eq_trans(eq_sym Act)Vu)as Q;injection Q as ->;exact Bu.
- exact P2.
Qed.
 
Definition Yg7M {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->YbS start y.
Definition Yg7N {F}(start:state 64 F)lower:=Yg7E start lower/\Yg7M start lower.
Theorem Yg7O input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg7N start lower ->Yg7G start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
assert(Out:forall rev,w2n op=YK7 rev ->YbS start y).
{ intros rev E;unfold w2w in Fetch;rewrite E in Fetch.
apply(Yg7L start x y u pc Bx Run Ey P2).
intros ev rec L Buf Fr Gap.
exact(Yg7K input ctxt s0 k a u rev ev rec D Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap L Buf Arena Body). }
destruct(N.eq_dec(w2n op)243)as[E|N1];[exact(Out false E)|].
destruct(N.eq_dec(w2n op)253)as[E|N2];[exact(Out true E)|].
exact(Disp head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena).
Qed.
 
End Qqm.
Module QbQB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QEL QoF Qce Qwt QadH.
Import SourceSemantics.
Import Qxk Q7B QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QeF Qe0 QbCV.
Import QGX Qnz Qzq Qrg Qw4 Qxb QbG Qd2 Qcc QnZ QBs QbY QHE QcW QNk QBe Qkf QbO Qgx QJg QLg QkD Qfa Qcw Qai QcM Qbx QG Qav Qa1 Qaj Qcg Qba QHF QOX QNR QCx QxX QqJ QI8 Qtm Q51 QHL Qil Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QbCl QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo3 QQd.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet QbBV.
Import Q93 Qe2 QdL Qrn Qb4 QaK QiT Qba Qcg Qat QaE Qa1 QbY QnZ QF9.
Import Qnz QaJ QeF Qpy FrameIterationWork Qje QaC QId Qbk Qei.
Import QIl QoR QHQ Qrg Qwj Qtm Qce Qk3 Qcl QcP Qbx Qrv Qdm QPM Qcv QdM QpK Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qcc Qqa QBK Qjr Qbf Qbg QlL Qc8 Qch Qsa.
Import QbBo QTY QbBr QbBs Qmp QbBu QbBy QbBz QbC0 QbC2 Qh7 QOI QbC1 Qk5 QbC3 QiC QbC5 QbC6 Qo3 QaU Qbu Q3W QbBt QbC7 Qbe QlM Qki QiX QkX QdZ Qa2 Qka QbD Qap QdV QhK QqK QbK QdE QaF Qil Q9c QbC8 QbC9 QbC4 QyR QDl Qpi Qd3 QbCA Qmg QhI Qe3 QbCB QbCE Qhv Qa0 Quh Qbl QcY Qcx QhO QXX Qgd Qsk QEh QI8 QCS Q35 Q53 QM1 Qby Qe7.
Import Qeq SiteTracker QjO.
Import QnC Qpm QdI QbCq QbCG QQX Qye QVc QC2 QlJ Qih QbCJ Qwk QHL QO6 QwS QPS QoS QfQ QOd QG1 Qkk QiJ QeN Qes Qfa QbO.
Import Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 Qbq QaI QaA Qbh QgJ Qaz Qbb Qk2 QqS QbBp Qaq QcK QaR Qnu Q45 Qi2.
Import list.
Import alist.
Import QbCr QqK QbCs QbCt QbCu QTy Qnj.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yg7P {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yj9 mark(effect_function YWk 5)body=true ->panSem.code start=Yh ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcF body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjb e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->Yad x ev ->Yaz x ev rec ->Yaz z ev rec ->P x ->P z) ->P e ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(body,e)=(o,y) ->YaX o ->P y/\Yjb e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjb e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YCx e x z ev rec D Bx))).
refine((YAp body e Q T _(Yo1 _ _ Q T YWk _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YWk in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjb e z ev rec)by(apply(Y5C e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Import QDl Qpi Qd3 QC2.
Lemma Yg7Q {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yh ->reached QG.entry_call start YM2 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yaz e ev rec ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YM2,e)=(o,y) ->YaX o ->Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
refine(proj2(Yg7P start e y YM2 YfPW ev rec(fun _=>True)o rdc_copy_checked Cs Root M Fr Gap _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
intros q Mark x r z At Bx Body Fl;exact(YfPi e ev cur gas M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
Qed.
 
Theorem Yg7R input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfPq input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaZ s(n2w 62)).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeP s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YM2 FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YM2(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg7Q start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
 
Lemma Yg7S {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yj9 mark(effect_function(YfPv w)5)body=true ->panSem.code start=Yh ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcF body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjb e x ev rec ->evaluate(q,x)=(r,z) ->YaX r ->globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->YN site w args ->Yjb e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->Yad x ev ->Yaz x ev rec ->Yaz z ev rec ->P x ->P z) ->P e ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(body,e)=(o,y) ->YaX o ->P y/\Yjb e y ev rec.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjb e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YCx e x z ev rec D Bx))).
refine((YAp body e Q T _(Yo1 _ _ Q T(YfPv w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPv,YWk in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Ykf body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjb e z ev rec)by(apply(Y5C e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjb e z ev rec)by(apply(Y5C e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma Yg7T {F}(start e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yh ->reached QG.entry_call start YHa e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->Yaz e ev rec ->evaluate(YHa,e)=(o,y) ->YaX o ->Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Se Run Flow.
refine(proj2(Yg7S start e y YHa(fun _=>false)(strlit "buffer_read")ev rec(fun _=>True)o reader_checked Cs Root M Fr Gap _ _ _ _ _ _ Logic.I Se Buf Arena Run Flow)).
all:try(repeat intro;exact Logic.I).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPu e ev cur gas bs M Fr(proj1(proj1 Se))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
Qed.
 
Theorem Yg7U input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfQ8 input ctxt s0 k s t data ev rec cur gas D Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeP s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Step Flow.
apply(YfQ4 s t data _ z r M Fetch Call(fun x y E=>YsA x y ev rec(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaX o)by(destruct o;exact Good||contradiction).
destruct(Yg7T start e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yep s e ev rec MG Sx)Body Fl)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQB.
Module QbQC.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2 QbBV.
Import Q93.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL.
Import SourceSemantics.
Import QlL Qc8 Qch Qsa Qai.
Import QbBo QTY QbBr Qaj Qav QcO QQ QbBs QbBt Qmp QbBu QbBy QbBz QbC0 Qye QbC2 Qh7 QOI QbK QbC1 Qau Qk5 Qby QbC3 QiC.
Import HostMemory.
Import QbC5 QbC6 Qo3 QaU Qbu Qao Qil Q9c QbC8 QbC9 QbC4 QyR QDl Qpi Qd3.
Import lemmas.
Import Qmg QbCB QbCE Qhv QXX QM1 Qe7.
Import Qeq SiteTracker QjO.
Import QbCL QbCK QbCI Qrv Qfb QqX Qfw QRK QbDo QbCH QbDm Qnj QbDp QbCM QbDq QbDr Qot QbU Qbk QdL Qi7 QaP Qjx QaK QkP Qc0 Qbo QbX Qdv Qf5 Qkz QkM QdH Qhy Qbg Qa6 QaU QhI Qe3 Qei Qe5 QaJ Qlv QaE Qat Qbn.
Import QI0 QI2 QIA QKT QdA QKl.
Import Qwt QadH Qxk Q7B QjC QrB QbCQ QRn Qa0 Ql8 QpY QbCS QbCR QeF Qe0 QbCV.
Import QGX Qnz Qzq Qrg Qw4 Qxb QbG Qd2 Qcc QnZ QBs QbY QHE QcW QNk QBe Qkf Qgx QJg QLg QkD Qcw QcM Qbx Qa1 Qcg Qba QHF QOX QNR QCx QxX QqJ QI8 Qtm Q51 Qil QbCW Quh QCS Qbu QJ9 Q9N QBq Qgk Qbt QbCP QVb QjV Qkx.
Import Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF QbCp QEN QcL Q69 QGz QnY Qf9 Qce QaY Qa5 QaG Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qa8 Qar3 Q35 Q53 Q5A QaL Qbl QhO QcY QPT QbCk QbCl Qo3 QQd Q3W QyR QbBt Qd3 QbC7 QbC4 QbC8 QDl Qpi Qbe QlM Qki QiX QkX QdZ Qa2 Qka QbD Qap QbCA QdV QhK QbK QdE QaF Qby Qcx QnC Qpm QdI QbCq QbCG QQX Qye QVc QC2 QlJ Qih QbCJ Qwk QHL QO6 QwS QPS QoS QfQ QOd QG1 Qkk QiJ QeN Qes Qfa QbO.
Import Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 Qbq QaI QaA Qbh QgJ Qaz Qbb Qk2 QqS QbBp Qaq QcK QaR Qnu Q45 Qi2 QbCr QqK QbCs QbCt QbCu QTy.
Import list.
Import alist.
Import extra.
Import Qpt.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yg7V {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:panSem.code start=Yh ->reached QG.entry_call start YvF e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcF YvF e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->Yaz x ev rec ->Yaz z ev rec ->P x ->P z) ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->Yo e hp0 ->w2n hp0<=scratchStart ->P e ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(YvF,e)=(o,y) ->YaX o ->P y/\Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjb e x ev rec/\Yo x hp0).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YCx e x z ev rec D Bx)|unfold Yo in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YAp YvF e Q T _(Yo1 _ _ Q T YfVe _ M 5)M YfLY _ YvF mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfVe,YWk in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf YvF e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf YvF e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf YvF e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Vx(Ybp _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfLZ in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfVd x z r Cx Body Fl)as ->.
destruct(YfVc x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yo in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YM3 _ _ _ _ _ _ Outside Closed RootS(proj1 M)(Yn _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybp _ _ _)(Ybp _ _ _)L(Ybp _ _ _)G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yjb e z ev rec)by(apply(Y5C e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.
Import QDl Qpi Qd3 QC2.
Lemma Yg7W {F}(start e y:state 64 F)ev rec cur gas o:panSem.code start=Yh ->reached QG.entry_call start YvF e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaz e ev rec ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YvF,e)=(o,y) ->YaX o ->Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Lc Gc Gc2 Alc Rfc Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
refine(proj2(Yg7V start e y ev rec hp0 cur gas(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Lc Gc Gc2 Alc Rfc Ptr High Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
 
Theorem Yg7X input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaz s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
split;[exact(YfVq input ctxt s0 k s t ev rec cur gas D Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)|].
set(en:=YaZ s(n2w 94)).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeP s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]YvF FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YvF(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg7W start(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQC.
Module QbQD.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2 QbBV.
Import Q93.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL.
Import SourceSemantics.
Import QlL Qc8 Qch Qsa Qai.
Import QbBo QTY QbBr Qaj Qav QcO QQ QbBs QbBt Qmp QbBu QbBy QbBz QbC0 Qye QbC2 Qh7 QOI QbK QbC1 Qau Qk5 Qby QbC3 QiC.
Import HostMemory.
Import QbC5 QbC6 Qo3 QaU Qbu Qao Qil Q9c QbC8 QbC9 QbC4 QyR QDl Qpi Qd3.
Import lemmas.
Import QbCA Qmg QhI Qe3 QbCB QbCE Qhv Quh Qbl QcY Qcx QhO QXX Qgd Qsk QEh QI8 QCS Q35 Q53 QM1 Qby Qe7.
Import QQX Qeq SiteTracker QjO QbCG.
Import QbCL QbCH QbCK QbCI Qcw Qba Qcg Qrv Qae Qot Qfb QqX Qaf QbCM Qbn QdZ Qbt Qfw QRK Qtl QT QU QIY Qa0 QaZ QaO QaG Qgy QfN QaC QbJ QaY Qdr QcJ QaB QaN QQ Qa8e QFV Qay Qir Qsw Qa8f Qpm Qbb QoM QcX.
Import QeA QQJ Qa5n Qa5m ProtectedGlobal Qa2 Qy2 Qak QaL QZ.
Import QfH Qaw Qa8g QN QsK QCl QFM QdA Qfu Qam Qua QPU QaP Qad Qhi QdI Qzk.
Import alignment.
Import Q4g Qcd Qzk QfH Qfu QbI Qsr QGj Qeq.
Import Qhv.
Import QbH QnL Qh7 QbDo QbCH QbDm Qnj QbDp QbCM QbDq QbDr Qot QbU Qbk QdL Qi7 QaP Qjx QaK QkP Qc0 Qbo QbX Qdv Qf5 Qkz QkM QdH Qhy Qbg Qa6 QaU QhI Qe3 Qei Qe5 QaJ Qlv QaE Qat Qbn.
Import QI0 QI2 QIA QKT QdA QKl.
Import Qwt QadH Qxk Q7B QjC QrB QbCQ QRn Qa0 Ql8 QpY QbCS QbCR QeF Qe0 QbCV.
Import QGX Qnz Qzq Qrg Qw4 Qxb QbG Qd2 Qcc QnZ QBs QbY QHE QcW QNk QBe Qkf Qgx QJg QLg QkD Qcw QcM Qbx Qa1 Qcg Qba QHF QOX QNR QCx QxX QqJ QI8 Qtm Q51 Qil QbCW Quh QCS Qbu QJ9 Q9N QBq Qgk Qbt QbCP QVb QjV Qkx.
Import Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF QbCp QEN QcL Q69 QGz QnY Qf9 Qce QaY Qa5 QaG Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qa8 Qar3 Q35 Q53 Q5A QaL Qbl QhO QcY QPT QbCk QbCl Qo3 QQd Q3W QyR QbBt Qd3 QbC7 QbC4 QbC8 QDl Qpi Qbe QlM Qki QiX QkX QdZ Qa2 Qka QbD Qap QbCA QdV QhK QbK QdE QaF Qby Qcx Qi2 QnC Qpm QdI QbCq QbCG QQX Qye QVc QC2 QlJ Qih QbCJ Qwk QHL QO6 QwS QPS QoS QfQ QOd QG1 Qkk QiJ QeN Qes Qfa QbO.
Import Qbs QaV Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 Qbq QaI QaA Qbh QgJ Qaz Qbb Qk2 QqS QbBp Qaq QcK QaR Qnu Q45 QbCr QqK QbCs QbCt QbCu QTy.
Import list.
Import alist.
Import extra.
Import Qpt QbEM QbEN Qcd Qan QCF QVj Qps.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yg7Y {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yh ->reached QG.entry_call start Yrt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcF Yrt e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yaz u ev rec ->Yad u ev ->Y8 u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yda,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->Yaz x ev rec ->Yaz z ev rec ->P x ->P z) ->Yo e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yrt,e)=(o,y) ->YaX o ->P y/\Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjb e x ev rec/\Yo x hp0/\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YCx e x z ev rec D Bx)|]].
unfold Yo in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine((fun q=>conj(proj1 q)(proj1(proj2 q)))(YAp Yrt e Q T _(Yo1 _ _ Q T YfPH _ M 5)M YfQB _ Yrt YfQZ e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPH in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfQa x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf Yrt e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YFi Look)as ->.
exact(Y3S(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfQa x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Ykf Yrt e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiV x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGI x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YNe Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YPg _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Ykm _(YjV 1)(Yi guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfQb x z args Yda ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfQC in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjb e y' ev rec)by(apply(Y5C e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YQ5 Yrt e Q(strlit "stack_push")).
{ unfold YQ5;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Ykf Yrt e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfQd y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybx(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YDe y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Yddr(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfQc(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YPr(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YQ5 Yrt e Q(strlit "pc_add")).
{ unfold YQ5;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfQa y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Ykf Yrt e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YiV y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGI y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaK;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfQY x z r Q Yrt e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Import QDl Qpi Qd3 QC2.
Lemma Yg7Z {F}(start e y:state 64 F)ev rec o:panSem.code start=Yh ->reached QG.entry_call start Yrt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaz e ev rec ->Yad e ev ->Y8 e ->Y3r e ->evaluate(Yrt,e)=(o,y) ->YaX o ->Yjb e y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(proj2(Yg7Y start e y ev rec hp0 Yc9 Yc8(fun _=>True)o Cs Root M Fr Gap Rlo _ _ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Logic.I Se Buf Arena Run Flow)).
all:repeat intro;exact Logic.I.
Qed.
 
Theorem Yg7a input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yaz s ev rec ->Yad s ev ->Y8 s ->Y3r s ->evaluate(YA,s)=(None,t) ->YdA s t ev rec/\Yad t ev.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call.
split;[exact(YfYL input ctxt s0 k s t ev rec D Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call)|].
set(en:=YaZ s(n2w 32)).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
refine(proj2(YdeP s t ev rec _ Fetch M Fr Gap(conj(proj1 Sx)Buf)_ Call)).
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfYH as(cost&R);pose proof YfYG as Fn.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Yrt FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yrt(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>YiQ x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YsA x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;assert(Fo:YaX o)by(destruct o;exact Flow||contradiction).
destruct(Yg7Z start(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Sx Buf Arena Rdy Body Fo)as((Ly&_) &By&_).
exact(conj(proj1 Ly)By).
Qed.
End QbQD.
Module BBCopy.
Import QY.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR Qsm QbQ9.
Import Qso BBPc.
Import Qrz QbQA QiC.
Import Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN Qcx QTy.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yyk(mem:YDB)(ev:word 64):bool:=
(w2n(Yaa mem ev 32)mod 32=?0) && (w2n(Yaa mem ev 64)<=?200000000).
Definition Yd9 {F}(s:state 64 F):=forall ev,YF s ev ->Yyk(memory s)ev=true.
Lemma YuL {F}(s:state 64 F)ev:Yad s ev ->Y8 s ->Yyk(memory s)ev=true ->Yj s ev 32=Word(Yaa(memory s)ev 32) /\Yj s ev 64=Word(Yaa(memory s)ev 64) /\
w2n(Yaa(memory s)ev 64)<=200000000/\w2n(Yaa(memory s)ev 32)mod 32=0/\w2n(Yaa(memory s)ev 32)<=scratchEnd.
Proof.
intros Buf(hp&fp' &sp& (Hp&Fp' &Sp) & (_&_&_&FS&SE&_))C.
unfold Yad in Buf;cbv zeta in Buf;destruct Buf as(fp&Fp&Lo&Len&Fit).
unfold Yyk in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
rewrite Fp in Fp';injection Fp' as<-.
split;[apply Ybp|split;[apply Ybp|split;[exact G|split;[exact A|lia]]]].
Qed.
 
Definition Yg7b {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
Yq2(dec_clock x)y j ->~YbP(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)) ->~(w2n op=32/\Y3r(dec_clock x)) ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->y=YjN(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y8(dec_clock x) ->YbS start y.
Definition Yg7c {F}(start:state 64 F)lower:=Yg7E start lower/\Yg7b start lower.
Theorem Yg7d input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yg7c start lower ->Yg7N start lower.
Proof.
intros D start U P(Clean&Disp);split;[exact Clean|].
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Pc Site Body Ey Fetch P2 Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Rlo:forall ev rec,Yaz a ev rec ->scratchStart<=w2n rec).
{ intros ev rec L;pose proof L as((V&Cu&_) &_& (e&c&E&C&_&Low&_)).
pose proof(eq_trans(eq_sym E)V)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym C)Cu)as Q;injection Q as ->;exact Low. }
assert(Lift:(forall ev rec,Yaz a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YdA a u ev rec/\Yad u ev) ->YbS start y)by exact(Yg7L start x y u pc Bx Run Ey P2).
assert(Prep:forall wide,(Yd9(dec_clock x)) ->eval a Yaq=Some(ValWord(n2w(Y5V wide)))->Y8g wide(dec_clock x)).
{ intros wide Ready Fs;split;[exists pc;split;[exact Pc|exact Fs]|].
intros ev Act;pose proof Bx as(ev0&rec0&_&_&_&L0&_&_&_&_&Buf0&_).
pose proof(eq_trans(eq_sym Act)(proj1(proj1 L0)))as Q;injection Q as ->.
pose proof(Ready ev0 Act)as C;unfold Yyk in C;apply andb_true_iff in C as(A&G);apply N.eqb_eq in A;apply N.leb_le in G.
split;[exact Buf0|apply Ye4Z;[exists(Yaa(memory(dec_clock x))ev0 32);split;[apply Ybp|exact A]|exact G]]. }
destruct AS as(((AML&Pb) &Pw) &Sh).
destruct(classic(List.In(w2n op)[55;57;62;94;82;83] /\Yd9(dec_clock x)))as[(Mem&Ready)|NCp].
- unfold w2w in Fetch.
destruct Mem as[E|[E|[E|[E|[E|[E|[]]]]]]];rewrite<-E in Fetch.
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuL a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7U input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuL a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7U input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuL a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7R input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+apply Lift;intros ev rec L Buf Fr Gap;destruct(YuL a ev Buf Arena(Ready ev(proj1(proj1 L))))as(Lc&Gc&Gc2&Alc&Rfc).
exact(Yg7X input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exfalso;destruct Pw as[Cl|NPw];[exact(NC Cl)|exact(NPw(Prep true Ready Fetch))].
+exfalso;destruct Pb as[Cl|NPb];[exact(NC Cl)|exact(NPb(Prep false Ready Fetch))].
- destruct(classic(w2n op=32/\Y3r(dec_clock x)))as[(E&Rd)|NK].
+unfold w2w in Fetch;rewrite E in Fetch.
apply Lift;intros ev rec L Buf Fr Gap.
exact(Yg7a input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap(Rlo ev rec L)L Buf Arena Rd Body).
+exact(Disp head x y j At Past On Run Next Cut Bx W pc u op(conj(conj(conj AML Pb)Pw)Sh)NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena).
Qed.
 
End BBCopy.
Module QbQE.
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
Import QN Qap Qb5 QoT QbK Qce.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaI Qb8V QhF QY QB4 QmA Qby Qb9 Qae QaA Qas QajJ.
Lemma YQ3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YeQ bs pl rows n bo arr tx log builder msg fence first s ->YJ9 s bs tx msg.
Proof.
intros(((_&Cache&Idx) &_) & (child&rec&a&b&_&_&_&_& (hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L) &_).
destruct(YUi s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
split;[exact Cache|split;[exact Idx|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj(proj2(proj1 Bind))Ta).
- exists b;exact(conj(proj2(proj1 BindB))Tb).
Qed.
Lemma Yg7e {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yby s msg ->YJ9 s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yad s child ->Ybg s child msg ->YeQ bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yj s msg 152=Word(Yx a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yj s msg 160=Word(Yx b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya8 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya8 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Yaa(memory s)msg 152=Yx a)by(change(theWord(Yj s msg 152)=Yx a);now rewrite WordA).
assert(B:Yaa(memory s)msg 160=Yx b)by(change(theWord(Yj s msg 160)=Yx b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y73 s hp a child RA Floor)(Y73 s hp b child RB Floor))))))).
Qed.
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
Import QG QN QQ QaK QJ Qaa Qba FrameIterationWork Qat QaE Qa1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qab FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import QXS Qaj QcM Qbx Qbk QQ.
Local Opaque evaluate Yh dispatcher guestAst.
Import Qba.
Import Qdb BBPc Qr9 Qso QiR QAa QbQ6 QbQ5 QbQ7 QT8 QbQ8 QKv Qav Qai Qcw.
 
Theorem Yg7f input ctxt s0 k lower head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->
(Yq2(dec_clock x)y j ->YbS start y) ->YbS start y.
Proof.
intros D start U P At Past On Run Next Cut Bx W Short.
apply(Yg6j input ctxt s0 k lower head x y j D U P At Past On Run Cut Bx W);[|exact Short].
intros pc u op a Pc Site Body Ey Fetch NAS NB La.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(Yg6n(dec_clock x)y j pc op Pc Fetch NAS NB)as[E|[Jm|[Ar|[Mf|[Pb|[Pw|Sf]]]]]].
- unfold w2w in Fetch;destruct E as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg6w false a u Ma Fetch Body La).
+exact(Yg6w true a u Ma Fetch Body La).
- unfold w2w in Fetch;destruct Jm as[Eq|Eq];rewrite Eq in Fetch.
+exact(Yg6t false a u Ma Fetch Body La).
+exact(Yg6t true a u Ma Fetch Body La).
- destruct Ar as(pc' &b&Pc' &Fb&Member);rewrite Pc in Pc';injection Pc' as<-.
exact(Yg74 input ctxt s0 k a u b D Site Fb Member Ma Body La).
- destruct Mf as(pc' &Pc' &F81);rewrite Pc in Pc';injection Pc' as<-.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
pose proof(Ymp start x Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
exact(YfVO a u Ma Arena F81 Body La).
- exact(Yg7C input ctxt s0 k lower false D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pb La).
- exact(Yg7C input ctxt s0 k lower true D U P head x y j pc u op At Past On Run Next Cut Bx W Pc Site Body Ey Fetch NAS Pw La).
- destruct Sf as(pc' &b&Pc' &Fb& (ev' &Act&Cell));rewrite Pc in Pc';injection Pc' as<-.
assert(Sa:Yrz a b)by(exists ev';exact(conj Act Cell)).
exact(Yg77 a u b Ma Sa Fb Body La).
Qed.
Lemma Yg7g {F}(s t:state 64 F)j:Yq2 s t j ->YfYU s t j.
Proof.
intros(((([Clean|([Clean|(pc&b&Pc&Fetch&Bad&N86&N87)] &No)] &_) &_) &_) &_);try(now left).
right;exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Nin:~List.In(w2n b)YfUb).
{ intro I;apply No;exists pc,b;auto. }
unfold YfUb,YfYS in*;cbn[List.In]in Nin|-*;intuition congruence.
Qed.
End QbQF.
Module QbQG.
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
Local Opaque Yh evaluate.
Import Qr8 Qas Qae Qn9 Qxq Qb4G Qt6 QLu QaI.
 
Lemma Yg7h(prior all:list table_instance):exists selected,forall r,List.In r selected<->List.In r all/\Yf8 prior(Yx r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(Yf8 prior(Yx a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Definition packet_live {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior,Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\
YRk lo prior/\
forall hp r,Yo s hp ->Ybd s hp r ->Yf8 prior(Yx r) ->Yaw(YcJ x parent)r.
Lemma YK9 {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\
forall r,List.In r L ->Yaw(YcJ x parent)r.
Proof.
intros(prior& (rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor&Apart).
destruct(Yg7h prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YwW s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;apply Spec in J as(J&Reg).
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
exact(Apart hp r(proj1 Lay)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Reg).
Qed.
End QbQG.
Module QbQH.
Import QbNj.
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
Local Opaque Yh evaluate.
Import Qr8 Qas Qae Qn9 Qxq Qb4G Qt6 QLu QaI QbQG Qaq.
Definition Yg7i {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=exists prior hp r b len c k,Yrx s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\
YRk lo prior/\Yo s hp/\Ybd s hp r/\
Yf8 prior(Yx r) /\Yg0Y s log address(Yx r) /\
YcJ s parent b len/\
YZ r c k/\w2n b<w2n c+k/\w2n c<w2n b+len.
Lemma Yg7j {F}(s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:YjM s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live s s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo \/Yg7i s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior&Live&Floor).
destruct(classic(Yg7i s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo))as[Bad|Safe];[now right|left].
destruct(Yg0b s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Live)as(xs&Trim&Spec).
exists xs;split;[exact Trim|split].
{ intros p Hp;exact(Floor p(proj1(proj1(Spec p)Hp))). }
intros hp r Hp Ready Reg b len c k Packet Row.
unfold YV;destruct(N.lt_ge_cases(w2n b)(w2n c+k));[|right;lia].
destruct(N.lt_ge_cases(w2n c)(w2n b+len));[|left;lia].
apply Spec in Reg as(Reg0&Ref).
exfalso;apply Safe;exists prior,hp,r,b,len,c,k.
refine(conj Live(conj Floor(conj Hp(conj Ready(conj Reg0(conj Ref(conj Packet(conj Row _))))))));split;lia.
Qed.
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
Import lemmas.
Import Qas Qaq Qae QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QaI Qb9.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import QkZ QaD QtH Qb4L Qxq QaR Qbq Qb8H Qb8j Qt6 QbQG Qn9 Qb4H QSK QdY QQ QaA Qb4G QN Qac.
Local Opaque evaluate Yh.
Lemma packet_journal {F}(x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcJ x parent b len ->YFx x tx log b len.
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
Lemma Yg7k {F}(x ep en:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YJ ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->evaluate(epilogue_call,x)=(None,ep) ->Yl en=Yl ep ->YIL x en log ->
(forall b len,YcJ en parent b len ->YcJ x parent b len/\
exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live x x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros M Tx Ord Low Regs Before After Run Frame Pass Back(prior&Rm&Fl&Clear).
exists prior;split.
- apply(YI2 ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame).
destruct(Y9Q x ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YI2 x ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YI2 w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YI2 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(YetR e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
- split;[exact Fl|].
intros hp r Hp Ready Reg b len c k Alloc Seg.
destruct(Back b len Alloc)as(Old&owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YFx x tx log b len).
{ apply(packet_journal x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf3z x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Yf8 prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Yf41 en log b len _ hp r(proj1(Pass b len _ Lo Size FitAll G))Hp Ready Reg c k Seg).
Qed.
End QbQI.
Module QbQJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qd0 QT QU QY QNS Qpz QbLW Quq Qc7 QQ Qbl Qaa Qao SiteTracker Q6A Qap QN Qak QcY Qeq QcX Qhv Qv3 Qab Qor.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation body_finish:=(Yi guestFn_finish_child).
Lemma Yg7l {F}(en caller:state 64 F)popped off size:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->lreach body_finish en Yso caller ->Ya caller(strlit "out_start")off/\Ya caller(strlit "out_size")size.
Proof.
intros Current Off Size At;cbn[Yi guestFn_finish_child body]in At.
Ltac next_output_binding At v Read:=let Path:=fresh "Path" in destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Path&_)|(v&Read&Path)];
[discriminate Path|clear At;rename Path into At].
next_output_binding At rec ReadRec.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some rec)in ReadRec;rewrite Current in ReadRec;injection ReadRec as<-.
do 7(let v:=fresh "field" in let H:=fresh "read" in next_output_binding At v H;clear H).
next_output_binding At offset ReadOffset.
lazymatch type of ReadOffset with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st popped 72 off offset R Off ReadOffset)as ->;clear R end.
next_output_binding At count ReadSize.
lazymatch type of ReadSize with eval ?st _=Some _=>assert(R:Ya st(strlit "rec")popped)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st popped 80 size count R Size ReadSize)as ->;clear R end.
lazymatch type of At with lreach ?tail ?st _ _=>split;unfold Ya;
[rewrite(YiR(strlit "out_start")tail st _ _ eq_refl At)
|rewrite(YiR(strlit "out_size")tail st _ _ eq_refl At)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end.
Qed.
Theorem Yg7m {F}(en caller:state 64 F)popped off size parent rec:mapped caller ->YH parent ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->lreach body_finish en Yso caller ->
(size=n2w 0 \/(Y0r parent rec caller/\Yd8(w2n rec)(globals caller) /\
forall len,Yj caller parent 32=panSem.Word len ->w2n off+w2n size<=w2n len)) ->output_window caller rec.
Proof.
intros M Parent Current Off Size At Fit.
destruct(Yg7l en caller popped off size Current Off Size At)as(O&Z).
exists size;split;[exact Z|];destruct Fit as[Zero|(Comp&Order&Req)];[now left|right].
destruct Comp as((mem&len&cap&fp&Mem&Len&Cap&Fp&Upper&Used&_) &_&Ev&_).
destruct Order as(fp' &sp&Fp' &_&Ceiling&Floor);rewrite Fp in Fp';injection Fp' as<-.
specialize(Req len Len);exists mem,off;split;[|split;[exact O|]].
- exact(YeI caller parent 24 mem Ev(Ycg caller parent 24 M Parent ltac:(lia)eq_refl)Mem).
- pose proof(w2n_lt fp)as Word;rewrite wadd by lia;lia.
Qed.
Theorem Yg7n {F}(en caller:state 64 F)q f args popped off size rec:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord popped) ->Yj en popped 72=panSem.Word off ->Yj en popped 80=panSem.Word size ->
(forall s,lreach body_finish en Yso s ->size=n2w 0 \/exists parent,YH parent/\Y0r parent rec s/\Yd8(w2n rec)(globals s) /\
forall len,Yj s parent 32=panSem.Word len ->w2n off+w2n size<=w2n len) ->lreach body_finish en q caller ->YN q f args ->bulk_f f=true ->YfWl caller f args rec.
Proof.
intros M Current Off Size Windows At Here Bulk;destruct(YfWm f Bulk)as[->| ->].
{ exfalso;pose proof(YfF _ _ _ _ _ _ At Here)as I;vm_compute in I;exact I. }
destruct(Yftp _ _ _ _ At Here)as(s&Scope&Copy).
apply(Yfti s caller q _ args rec(Yc2 _ _ _ _(proj1 M)Scope));try assumption.
destruct(Windows s Scope)as[Zero|(parent&Record&Rest)].
- destruct(Yg7l en s popped off size Current Off Size Scope)as(_&Z).
exists size;split;[exact Z|now left].
- exact(Yg7m en s popped off size parent rec(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))Record Current Off Size Scope(or_intror Rest)).
Qed.
End QbQJ.
Module QWy.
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
Import QNS QPY Qpz Qv3 QU QpU QaF QZ Qap Qbl QY SiteTracker QbQJ QJ QQ QT QN Qao Qaa Qab Qby Qcx QcY Qrq QxF Qag ProtectedGlobal Qcc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yg7o {F}(en u:state 64 F)q args rec parent:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->YH parent ->let base:=Yaa(memory en)parent 24 in
let off:=Yaa(memory en)rec 72 in
let size:=Yaa(memory en)rec 80 in(0<w2n size ->scratchStart<=w2n base/\ w2n base+w2n off<dimword 64) ->
(forall ds arm s len,lreach(Yi guestFn_finish_child)en Yd5 ds ->memory ds=memory en ->YF ds parent ->
(arm=YjF \/arm=Yld) ->evaluate(arm,ds)=(None,s) ->lreach(Yi guestFn_finish_child)en Yso s ->eval s(Yk4 128)=Some(ValWord len) ->0<w2n len ->0<w2n size ->Yj s parent 24=Yj ds parent 24) ->lreach(Yi guestFn_finish_child)en q u ->YN q(strlit "memcpy")args ->YevO u args.
Proof.
intros M Cur Parent Fr base off size Fits Keep Site Here d src n Av.
destruct(Yftn en u q args Site Here)as(ds&arm&s&Dispatch&Mem&Active&Which&Run&Scope&Copy).
assert(Word:Yj en rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
pose proof(Active rec parent Cur Word)as Ev.
destruct(Yg7l en s rec off size Cur(Ybp _ _ _) (Ybp _ _ _)Scope)as(Off&Size).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Scope))as Ms.
destruct(Yfth s u q args size(proj1 Ms)Size Copy Here d src n Av)as(len&Len&Min&Pos&Dst).
assert(Sz:0<w2n size)by lia;assert(Ln:0<w2n len)by lia.
pose proof(Keep ds arm s len Dispatch Mem Ev Which Run Scope Len Ln Sz)as Same.
assert(Es:YF s parent).
{ assert(K:keeps_key(strlit "ev")Ymw arm=true)by(destruct Which as[->| ->];vm_compute;reflexivity).
unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(arm,ds)
(Yc2 _ _ _ _(proj1 M)Dispatch)K None s Run);exact Ev. }
assert(Cell:Yj s parent 24=panSem.Word base).
{ rewrite Same;unfold Yj;rewrite Mem;apply(Ybp en parent 24). }
pose proof(YeI s parent 24 base Es(Ycg s parent 24 Ms Fr ltac:(lia)eq_refl)Cell)as Base.
rewrite(Dst base off Base Off);destruct(Fits Sz)as(Low&Fit).
rewrite<-(n2w_w2n off)at 1;rewrite(Yq base(w2n off)Fit);lia.
Qed.
Import QaP QIe QbK.
Lemma Yg7p {F}(en:state 64 F)parent rec:holds(suspended_output parent rec)(memory en) ->Yad en parent ->0<w2n(Yaa(memory en)rec 80) ->scratchStart<=w2n(Yaa(memory en)parent 24) /\
w2n(Yaa(memory en)parent 24)+w2n(Yaa(memory en)rec 72)<dimword 64.
Proof.
intros(_&_&Requested)(fp&Fp&Low&Len&Limit)Pos;split;[exact Low|].
destruct Requested as[Z|Fit];[rewrite Z in Pos;change(0<0)in Pos;lia|pose proof(w2n_lt fp);lia].
Qed.
End QWy.
Module QbQK.
Import QkW.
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
Import QNS SiteTracker QDC Qpz Qjr QY QN QT Qpj QU.
Open Scope N_scope.
Import QSO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcZ QNY Qac QkA.
Lemma Yg7q {F}(e ds:state 64 F)rec parent previous kind msg:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YiM e rec parent previous kind msg ->kind<>n2w 2 ->lreach(Yi guestFn_finish_child)e Yd5 ds ->Yl ds=Yl(Yfn e parent previous).
Proof.
intros Cur(Par&Prev&Tag&_)Other R.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YEC sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
assert(P0:Yj e rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
lazymatch type of Ev1 with eval ?sn _=Some ?a=>assert(Tp:a=ValWord parent)by(apply(YEC sn rec 0 parent a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact P0|exact Ev1])end.
subst v1 v2.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>set(entry:=sn)in*;assert(W:Ya entry(strlit "kind")kind/\Ya entry(strlit "parent")parent/\Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity);destruct W as(K&Pp&Re);assert(NK:~Ya entry(strlit "kind")(n2w 2))by(unfold Ya in K|-*;rewrite K;intro Eq;apply Other;now injection Eq);pose proof(YdEq entry mid NK Create)as Eq;subst mid end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pp in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate].
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?expr]=>destruct(eval st expr)as[val|]eqn:Read in SetRec end;[|discriminate].
pose proof(YEC _ rec 8 previous val Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate].
reflexivity.
Qed.
End QbQK.
Module QbQL.
Import QkW.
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
Import QNS SiteTracker QDC Qpz Qjr QY QN QT Qpj QU.
Open Scope N_scope.
Import QSO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yg7r {F}(e ds:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->lreach(Yi guestFn_finish_child)e Yd5 ds ->FLOOKUP(locals ds)(strlit "kind")=Some(ValWord kind).
Proof.
intros Cur Tag R.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]];
[|exfalso;refine(Yfu1 _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(YZA _ _ _ _ SetRec)as(_&Lrec);destruct(YZA _ _ _ _ SetEv)as(_&Lev).
rewrite Lrec,Lev,(YlD(strlit "kind")Ycs eq_refl _ _ None Create Logic.I).
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YEC sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(f_equal(@Some _)T).
Qed.
Lemma Yg7s {F}(e:state 64 F)rec kind:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->kind<>n2w 2 ->
~(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true).
Proof.
intros Cur Tag Other(ds&w&R&Test&B).
cbn[eval]in Test;rewrite(Yg7r e ds rec kind Cur Tag R)in Test.
assert(Z:asm.word_cmp asm.Equal kind(n2w 2)=false)by(cbn[asm.word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
change(Some(ValWord(if asm.word_cmp asm.Equal kind(n2w 2)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite Z in Test;injection Test as<-;discriminate B.
Qed.
End QbQL.
Module Q2W.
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
Import QNS QvL QRa QSO SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qrq QxF QmG QyS QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3 Qac Qah Qdu Qag Qay Ql3 Qr0 QrG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yg7t:=match Yd5 with Seq(If _ c _)_=>c|_=>panLang.Skip end.
Definition Yg7u:=match Yg7t with Dec _ _ _(If _ _ b)=>b|_=>panLang.Skip end.
Definition Yg7v:=match Yg7u with Seq _(Seq r _)=>r|_=>panLang.Skip end.
Example creation_set_retdata_shape:Yg7v=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Proof. reflexivity. Qed.
Definition Yg7w {F}(x u:state 64 F):=
(exists a b c,evaluate(Yh0,x)=(None,a) /\evaluate(YUW,a)=(None,b) /\
evaluate(YpL,b)=(None,c) /\evaluate(YoJ,c)=(None,u)) \/
(exists a y args body ls rt val z,evaluate(Ydb,x)=(None,a) /\evaluate(Yg7v,a)=(None,y) /\
QJ.entry_call y(strlit "address_to_u256")args body ls rt/\
evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) /\u=set_var(strlit "av")val(set_locals(locals y)z)).
Lemma Yg7x {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yi guestFn_finish_child)e Ycs sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycs,sn)=(None,mid) /\
lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
Yg7w(set_var(strlit "empty")v ds)u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfu2 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yftq _ _ _ _ SetRec)as(_&Krec).
destruct(Yftq _ _ _ _ SetEv)as(_&Kev).
pose proof(YlD(strlit "parent")Ycs eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yi guestFn_finish_child)e Ycs sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycs,sn)=(None,mid) /\
lreach(Yi guestFn_finish_child)e Yd5 d/\memory d=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg7w.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|(body&ls&rt&val&z&En&Run&_&Pa3&Ra3)];[notsite Here|].
destruct(call_leaf _ _ _ _ _ _ Ra3 Logic.I)as(_& ->).
exists a,y;eexists;exists body,ls,rt,val,z;split;[exact Ea|split;[exact Ey|split;[exact En|split;[exact Run|reflexivity]]]].
Qed.
Import Qql QcD QbH.
 
Definition Yg7y:=fold_left YaEv(map strlit["bswap64";"u256_from_be";"address_to_u256"])no_reads.
Lemma Yg7z {F}:@read_env F Yg7y.
Proof. exact(YoE YaEv(@read_env F)(@YaEw F)_ _ Yhb). Qed.
Lemma Yg80 {F}(y z:state 64 F)args body ls rt val:code y=Yh ->QJ.entry_call y(strlit "address_to_u256")args body ls rt ->evaluate(body,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->memory z=memory y/\globals z=globals y.
Proof.
intros C(vs&_&Look&_)Run;rewrite C in Look.
assert(A:Yg7y(strlit "address_to_u256")=true)by(vm_compute;reflexivity).
pose proof(Yg7z _ A vs body ls rt Look(set_locals ls(dec_clock y))z _ C Run)as D.
exact(conj(f_equal fst D)(f_equal snd D)).
Qed.
 
Lemma Yg81 {F}(a y:state 64 F)(parent ew:word 64):code a=Yh ->YF a parent ->YH parent ->FLOOKUP(globals a)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yg7v,a)=(None,y) ->YfTW a y parent/\YTO a y.
Proof.
intros C Ev Fr Emp E.
assert(K:YTO a y).
{ intros k I;refine(Yar k YfTk _(Yg7v,a)C _ None y E).
- exact(proj1(forallb_forall _ _)(proj1 YfTo)k I).
- revert k I;apply(forallb_forall(fun k=>keeps_key k YfTk Yg7v));vm_compute;reflexivity. }
split;[|exact K].
rewrite creation_set_retdata_shape in E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals a)(strlit "empty"))as[ve|]in Args;try discriminate Args.
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros w Hw;change(memory z w=memory a w).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Ydit en z parent ew rv C Ev eq_refl Emp Fr Run w Hw)end.
Qed.
 
Definition Yg82:=Eval vm_compute in call_closure 5000[] (Qci.callees Ycs).
Definition Yg83 f:=existsb(fun g=>bool_decide(g=f))Yg82.
Lemma Yg84 {F}(sn mid:state 64 F)r:code sn=Yh ->evaluate(Ycs,sn)=(r,mid) ->FLOOKUP(globals mid)(strlit "evm_empty")=FLOOKUP(globals sn)(strlit "evm_empty").
Proof.
intros C E;refine(Yar _ Yg83 _(Ycs,sn)C _ r mid E);vm_compute;reflexivity.
Qed.
 
 
Theorem Yg85 {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\exists hp,Yo mid hp/\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Ygu u parent/\YdAN u parent.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg7x e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room&hp&Hp&Hpl).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Ygu x parent)by(apply(Yftt mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:YqY x parent prev)by exact(YfU3 mid x parent prev Memx Room).
assert(Csn:code sn=Yh)by(change(code(Yl sn)=Yh);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg84 sn mid None Csn F4);change(FLOOKUP(globals(Yl sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yo x hp)by(unfold Yo;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfTz x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
destruct(YfTw x u parent Px W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evx)(conj Pu Wu)).
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydb _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YQ _ _ _ _ Ea Mx)as Ma.
destruct(Yg81 a y parent ew(proj1 Ma)(YIf _ _ _ Ka Evx)Fr(YfTs _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg80 y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfTW x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfTc _ _ _ _(YfTa _ _ _ Pa)Wy a0 H0). }
assert(K:YTO x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfTr _ _ _ Ka Ky k I). }
destruct(YfTw x w parent Px W K)as(Pu&Wu).
exact(conj(YIf _ _ _ K Evx)(conj Pu Wu)).
Qed.
Theorem Yg86 {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->YH parent ->Ygu e parent ->YqY e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yo e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Yh0,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yi guestFn_finish_child)e Yd5 ds ->memory ds=memory e ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yi guestFn_finish_child)e Ycs sn ->Yl sn=Yl e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(Ycs,sn)=(None,mid) ->Ygu mid parent/\YqY mid parent prev/\exists hp,Yo mid hp/\w2n hp<=scratchStart) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Yh0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yi guestFn_finish_child)e Yd5 ds ->evaluate(Ydb,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "stack_push")args ->YF u parent/\Ygu u parent/\YdAN u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(Yftu e u q args rec parent prev hp ew M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
exact(Yg85 e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Q2W.
Module QbQM.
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
Import QNS QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QBr QY QpU Qap QaF Qao QdZ Qei QQ Qce QbD Qae QN QT QJ Qpj QU Qab Qaa QcX Qby Qd3.
Import QSO Qa0 QvL QkW Qac.
Import QRa Q2W QyS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yg87 {F}(e ds:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(Yh0,ds)=(None,a) /\evaluate(YUW,a)=(None,b) /\
evaluate(YpL,b)=(None,c) /\u=c/\q=YoJ) \/
(exists a,evaluate(Ydb,ds)=(None,a) /\lreach(Yi guestFn_finish_child)e Yue a/\u=a/\q=YoJ).
Lemma Yg88 {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory e/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
Yg87 e ds q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
pose proof(YlD(strlit "kind")Ycs eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(Yftk sn mid gwz Test Message Create)as Same end.
destruct(Yftq _ _ _ _ SetRec)as(_&Krec).
destruct(Yftq _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg87.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(YfF _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(YfF _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[exact Pa1|split;[reflexivity|rewrite Eq;reflexivity]]].
Qed.
 
Definition Yg89 {F}(x:state 64 F)(q:prog 64)(u:state 64 F):=
(exists a b c,evaluate(Yh0,x)=(None,a) /\evaluate(YUW,a)=(None,b) /\
evaluate(YpL,b)=(None,c) /\u=c/\q=YoJ) \/
(exists a,evaluate(Ydb,x)=(None,a) /\u=a/\q=Yg7v).
Lemma Yg8A {F}(e u:state 64 F)q args:lreach(Yi guestFn_finish_child)e q u ->YN q(strlit "set_retdata")args ->
(exists ds w,lreach(Yi guestFn_finish_child)e Yd5 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->exists sn mid ds v,lreach(Yi guestFn_finish_child)e Ycs sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycs,sn)=(None,mid) /\
lreach(Yi guestFn_finish_child)e Yd5 ds/\memory ds=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals mid)k) /\
Yg89(set_var(strlit "empty")v ds)q u.
Proof.
intros R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yi guestFn_finish_child)e)as P.
unfold Yi in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfu2 e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
destruct(YZA _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(YZA _ _ _ _ SetEv)as(Mev&Lev).
destruct(Yftq _ _ _ _ SetRec)as(_&Krec).
destruct(Yftq _ _ _ _ SetEv)as(_&Kev).
pose proof(YlD(strlit "parent")Ycs eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>lazymatch type of P with lreach _ _ _ ?d=>assert(Front:lreach(Yi guestFn_finish_child)e Ycs sn/\Yl sn=Yl e/\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(Ycs,sn)=(None,mid) /\
lreach(Yi guestFn_finish_child)e Yd5 d/\memory d=memory mid/\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 0=panSem.Word parent ->FLOOKUP(globals d)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals d)k=FLOOKUP(globals mid)k));
[|destruct Front as(F1&F2&F3&F4&F5&F6&F7&F8);adv Pb Rb Here;lazymatch type of Pb with lreach _ _ _(set_var _ ?vv d)=>exists sn,mid,d,vv end;refine(conj F1(conj F2(conj F3(conj F4(conj F5(conj F6(conj F7(conj F8 _))))))))]end end.
{ split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[exact P|split;[now rewrite Mrec,Mev|split]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(Yftm _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(Yftl e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1);reflexivity. }
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold Yg89.
- left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here| |exfalso;pose proof(YfF _ _ _ _ _ _ Ra4 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|split;[reflexivity|rewrite Eq;reflexivity]]]].
- right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(y&Ey&Pa2&Ra2)]];[notsite Here| |exfalso;pose proof(YfF _ _ _ _ _ _ Ra2 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
exists a;split;[exact Ea|split;[reflexivity|rewrite Eq;reflexivity]].
Qed.
End QbQM.
Module QbQN.
Import QWy QSO QPY.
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
Import QN Qap QQ QaP Qb5 QoT QnW QbK Qwc Qxb Qar QbNo QY QT Q96 QNY QcZ QJE QeN QfQ QVl Qce QoF Qdv QbP.
Import QbQK QbQL QkW SiteTracker QRa QvL QdZ QaF Qao QmG QhF Qab QU QB4 Qei.
Import Qae Qpz Qrq QbQM QBr QbE5 QRG Qo3 QaU Qb5I QJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem Yg8B {F}(head s:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->Ya5 s child rec ->YiM s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YUw s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycr s bs tx msg fence first[(parent,previous)] ->Ycu s parent previous ->YIT s parent bs pl rows n bo arr tx log builder msg fence first ->YuC s parent fence ->
(forall q t args,lreach(Yi guestFn_finish_child)s q t ->YN q(strlit "memcpy")args ->YevO t args) /\
(forall q t args,lreach(Yi guestFn_finish_child)s q t ->YN q(strlit "stack_push")args ->YF t parent/\Ygu t parent/\YdAN t parent) /\
(forall q t args body ls rt r z,lreach(Yi guestFn_finish_child)s q t ->YN q(strlit "set_retdata")args ->QJ.entry_call t(strlit "set_retdata")args body ls rt ->evaluate(body,set_locals ls(dec_clock t))=(r,z) ->Yaf r ->handled_child_return(set_locals ls(dec_clock t))body r).
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor.
pose proof Stack as(Ev&Cur& (ew&Empty) &PS).
pose proof Link as(Par&_&Tag&_).
assert(Word:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Par).
assert(Placed:Ygu s parent).
{ destruct PS as(b&sp&cap&fp&top&_&_&_&_&_&_&_&S&T&H&I&J).
destruct Saved as(b' &sp' &cap' &A&B&D&E&F1&F2&F3).
exists b',sp',cap',fp,top;repeat split;try tauto;lia. }
assert(Room:YqY s parent previous)by(left;exact(proj1 SO)).
destruct(proj1(proj1 Gs))as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(R:YH child/\YpU s child).
{ destruct Joint as(_& (ev&rc&a&b&Fc&_&_& (V&_) & (h&old&fresh&warm&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&Rows) &L) &_).
unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
destruct(YUi s h bound child msg old fresh warm a b _ W Group Rows L)as(_&TA&TB).
split;[exact Fc|right;exists h,a,b;split;[unfold YeV in*;tauto|change(w2n h<=scratchStart)in Hi;exact(N.le_trans _ _ _ Hi(proj1 Fc))]]. }
pose proof(Yfu8 s child parent M Ev(proj1 R)Fr ltac:(lia)(proj2 R))as Roll.
assert(Merge:forall ds a,lreach(Yi guestFn_finish_child)s Yd5 ds ->memory ds=memory s ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals s)k) ->evaluate(Ydb,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart).
{ intros u v Ds Mem Act Keys0 Run.
pose proof(Yg7q s u rec parent previous kind message Cur Link Kind Ds)as Frame.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Ch:Ya u(strlit "child")child)by(unfold Ya;rewrite(YTA s u Ds);exact Ev).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Mu.
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
destruct(Yg0p head u v child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Run)as(Gv&_&Fields).
destruct(proj1(proj1 Gv))as(h&_&_&_&Ptr&_&Hi&_).
split;[exact Fields|exists h;exact(conj Ptr Hi)].
}
split.
{ intros q t args Reach Here.
refine(Yg7o s t q args rec parent M Cur Par Fr(Yg7p s parent rec SO Buf)_ Reach Here).
intros ds arm u len D Mem Evd Which Run Scope Size Pos RoomSize.
exact(Yfu6 s rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge
ds arm u len parent rec D Mem Evd Which Run Scope Size Pos Cur RoomSize). }
split.
- intros q t args Reach Here.
refine(match Yftv s t q args rec parent previous hp ew M Cur Word Fr Placed Room Low Gap Hp Limit Empty Roll Merge Reach Here with|or_introl Bad=>False_rect _(Yg7s s rec kind Cur Tag Kind Bad)
|or_intror Good=>Good end).
- intros q t args body ls rt r z Reach Here Enter Run Flow.
destruct(Yg88 s t q args Reach Here)as[Bad|(ds&Ds&Mem&Act&Keys&Prefix)].
{ exact(False_rect _(Yg7s s rec kind Cur Tag Kind Bad)). }
pose proof(Act rec parent Cur Word)as Ed.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Ds))as Md.
assert(Keep:YF t parent/\parent_fields ds t parent).
{ destruct Prefix as[(a&b&c&Ea&Eb&Ec& -> &_)|(a&Ea&_& -> &_)].
- assert(Acc:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
pose proof(YQ _ _ _ _ Ea Md)as Ma.
pose proof(pre_keys Yh0 _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(pre_keys YnM _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YIf _ _ _ Ka Ed)as Ae.
exact(conj(YIf _ _ _ Kc Ae)(YfTb _ _ _ _(Roll ds a Ds Mem Ed Keys Ea)
(YfTe a c parent None(proj1 Ma)Ae Fr Acc))).
- exact(conj(YIf _ _ _(pre_keys Ydb _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)Ed)
(proj1(Merge ds a Ds Mem Ed Keys Ea))). }
destruct Keep as(Et&Ft).
assert(Zero:Yj t parent 216=panSem.Word(n2w 0)).
{ rewrite(Ft 216 ltac:(cbn;tauto));unfold Yj;rewrite Mem;exact(proj1 SO). }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mt.
destruct(YfWy t args body ls rt(proj1 Mt)Enter)as(p&nv&_& -> &Ln).
set(en:=set_locals ls(dec_clock t))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Ykm _(YjV 4)(Yi guestFn_set_retdata)ltac:(vm_compute;reflexivity)en z _(proj1 Mt)Run). }
destruct(N.eq_dec(w2n nv)0)as[Z|NZ].
+assert(nv=n2w 0)by(rewrite<-(n2w_w2n nv),Z;reflexivity);subst nv.
eapply clear_retdata_case;[exact Et|exact Fr|exact Ln].
+eapply grow_retdata_case with(ev:=parent)(len:=nv)(cap:=n2w 0);[exact Et|exact Fr|exact Ln| |change(0<w2n nv);lia].
exact(YSQ en parent 216 _ Mt Fr Et ltac:(cbn;tauto)Zero).
Qed.
End QbQN.
Module Q7w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV Q0s QPa QbU QbX Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg Qb5E Q9Z Qom QakK QakJ QTD QvT QiF QbB QdT QbD Qhy Qfb.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yg8C(call z:state 64 F)ev len cap rv:mapped call ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YF call ev ->YH ev ->Ya call(strlit "n")len ->eval call(Ya9(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->evaluate(Yi guestFn_set_retdata,call)=(Some(panSem.Return rv),z) ->reg call ->exists dst,Yj z ev 144=Word dst/\Yj z ev 216=Word len/\
Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns z dst(w2n len) /\
reg z/\(forall a,watch a ->memory z a=memory call a).
Proof.
intros M Owned Room Before Ev Fr Arg Cap Grow Run Reg.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yqj ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Ydgt call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(YdgA call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Y93 hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity|unfold top,Y93,Yab;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
exists hp;split;[exact Destination|split;[exact Capacity|split]].
- refine(Yevo call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top(w2n len)M Reg Owned Frame ltac:(lia)_ _);now rewrite Keys,FLOOKUP_UPDATE.
- split;[refine(YgM call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE|].
intros a A;apply Keep;pose proof(Fits _ _ Owned);pose proof(Before a A);lia.
Qed.
Definition Yg8D(call:state 64 F)ev:=Yj call ev 216=Word(n2w 0) \/exists dst cap,Yj call ev 144=Word dst/\Yj call ev 216=Word cap/\
Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Lemma Yg8E(call:state 64 F)ev(len cap:word 64):mapped call ->YF call ev ->YH ev ->Yg8D call ev ->eval call(Ya9(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ya9(strlit "ev")144)=Some(ValWord dst) /\
Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap).
Proof.
clear watch;intros M Ev Fr[Zero|(dst&saved&D&C&A)]Read NZ Fits.
- rewrite(QRG.YSQ call ev 216 _ M Fr Ev ltac:(cbn;auto)Zero)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
- rewrite(QRG.YSQ call ev 216 _ M Fr Ev ltac:(cbn;auto)C)in Read.
injection Read as<-;exists dst;split;[exact(QRG.YSQ call ev 144 _ M Fr Ev ltac:(cbn;auto)D)|exact A].
Qed.
Theorem Yg8F(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->Ybh x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ya9(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ya9(strlit "ev")144)=Some(ValWord dst) /\
Yevl bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yaf r ->step call z.
Proof.
intros M Owned Room Before Ev Fr(empty&Empty)Enter call Reuse Run Flow.
pose proof(YDT x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:YnD(strlit "set_retdata")=Yi guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QvT.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(Yfh val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yi guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yqj ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(decide(len=n2w 0))as[->|Nonzero].
- destruct(Y65 call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(YevJ _ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Owned Room Before _ Run).
split;[intros;now rewrite G|intros a Low;exact(W a(Away a Low))].
- destruct(YCC call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(Yevn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
call z ev dst cap len rv M Room Before Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run). }
intros Reg;destruct(Yg8C call z ev len cap rv M Owned Room Before Ev Fr Arg Cap Grow Run Reg)as(dst&_&_&_&Result);exact Result.
Qed.
End Retdata.
End Q7w.
Module QbQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOx QcN QiL QaR QQ QG Qae QJ Qac QU Qbo QaU QT QN Qad.
Open Scope N_scope.
Import Qb8a Qb8Z Ql8 QnV Qbn.
Theorem Yg8G {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached YDR s(Yi guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yz ->Yo s hp ->Yf3Z s en hp ->reg en ->evaluate(Yi guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->reg fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YDR,s)=(r,t) ->YaX r ->reg s ->reg t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf3U s t err(proj1 M)Run). }
2:{ exfalso;refine(YdP6 _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf3b s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(YgM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec)as(Rt&W).
split;[exact(Ygb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QbQO.
Module QbQP.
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
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Q6E Qah QwH.
Theorem Yg8H {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->evaluate(Yi guestFn_create_finish,s)=(Some(panSem.Return ret),t) ->exists n(x u:state 64 F),Yj s child 128=panSem.Word n/\FLOOKUP(locals x)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\w2n n<=65536/\Ya x(strlit "n")n/\code x=code s/\memaddrs x=memaddrs s/\Yy x=Yy s/\Yy u=Yy t/\reached(Yi guestFn_create_finish)s YcQv x/\evaluate(YcQv,x)=(Some(panSem.Return ret),u).
Proof.
intros Kid Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(codeval&z&ReadCode&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nval&u&Read&Checks& ->).
lazymatch type of Checks with evaluate(Seq ?p ?q,?st)=_=>pose proof(YcQt p q st u ret eq_refl Checks)as Later;set(x:=st)in Later end.
assert(Reached:reached(Yi guestFn_create_finish)s YcQv x).
{ pose proof(reached_root(Yi guestFn_create_finish)s)as P.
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
lazymatch type of Read with eval ?st _=_=>assert(K:Ya st(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid);exact(Yme _ _ _ _(QU.Ybe st _ _(n2w 128)K)Read)end.
Qed.
End QbQP.
Module QbQQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF QZ Qap Qad Qbo Qae QJ QQ QG QN QT Qbt QCM QrE QHU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yg8I {F}(x t:state 64 F)f args body ls rt r frame hp:let call:=set_locals ls(dec_clock x)in
mapped x ->YF x frame ->YH frame ->Yo4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->Yo call hp ->aligned 3 hp ->w2n hp<=w2n Yz ->table_heap_frame call t hp hp/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals call)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals call)(strlit "bal_idx_accts").
Proof.
intros call M Active Fr Fee Enter Run Ptr A Cap.
pose proof(Yeq1 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yg3 body call a(proj1 M)(YRB x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- constructor;[exact Ptr|exact Top|exact A|exact(conj(N.le_refl _)Cap)|apply G|apply G|exact D|exact B|exact Low];cbn;auto.
- split;apply G;unfold dispatch_names;cbn;intuition congruence.
Qed.
End QbQQ.
Module QbQR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QavS QaF Qap QZ QHU QcN QaR Qbo Qae QJ Qaf Qab Qaa QQ QG QT QN QbI QwG QdT Qam QaU Qd2 Qa2 Qag ProtectedGlobal Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yg8J f:=f=strlit "refill_frame_state_gas" \/f=strlit "frame_halt".
Theorem Yg8K {F}(s t:state 64 F)f args p ls rt child r:mapped s ->Yg8J f ->QJ.entry_call s f args p ls rt ->YH child ->YF s child ->let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->Yaf r ->forall h,Yo en h ->w2n h<=w2n Yz ->alignment.aligned 3 h ->table_heap_frame en t h h/\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts").
Proof.
intros M Names Enter Fr Ev en Run Flow h Ptr Max Al.
destruct(YcD s t f args p ls rt r(proj1 M)ltac:(destruct Names as[->| ->];vm_compute;reflexivity)Enter Run Flow)as[v ->].
assert(Check:Yeq0 p=true/\forall a,w2n a+8<=w2n h ->memory t a=memory en a).
{ destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "refill_frame_state_gas")=Some([],(Yi guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj s(strlit "refill_frame_state_gas")vs[]_ One p ls rt(proj1 M)Fn ltac:(rewrite(proj1 M);exact Look))as ->.
split;[vm_compute;reflexivity|intros a Low].
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCC en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
apply(Yay9 en t child left spill v Ev L S Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yz)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia].
- assert(Fn:FLOOKUP Yh(strlit "frame_halt")=Some([(strlit "err",One)],(Yi guestFn_frame_halt,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(err&_&Err& ->).
split;[vm_compute;reflexivity|intros a Low].
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCC en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(YayA en t child spent left err v Ev Err S L Run);intros i I.
apply(heap_away_child child a Fr);[change(w2n Yz)with scratchStart in Max;lia|destruct I as[<-|[<-|[<-|[]]]];lia]. }
destruct Check as(G&Words);unfold Yeq0 in G;rewrite forallb_forall in G.
assert(Globals:forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k).
{ intros k K;exact(YbI k _(Ybx k 4)p(G k K)en t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[constructor|split];try assumption;try(apply Globals;cbn;tauto).
- unfold Yo;rewrite Globals by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Max).
Qed.
End QbQR.
Module QbQS.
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
Import QJ Qaf Qac QT QN Qhm Qay Qam Qdj QaEz QaB QcJ QU QQ QaL QaG QZ Qaa QaF Qi7 Q5z Qrn Qe2 QdL.
Open Scope N_scope.
Import Parameters.
Import Qac Qah QJ Qbu QdN Qbn QaU.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
 
Lemma Yg8L(Q:state 64 F->Prop)f args tag key h:tag=strlit "EvmErr" ->
(forall s body ls rt r z,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z) ->Yd0 root start P h ->forall s r t,reached root start(panLang.Call(Some(None,Some(tag,(key,h))))f args)s ->P s ->Q s ->evaluate(panLang.Call(Some(None,Some(tag,(key,h))))f args,s)=(r,t) ->YaX r ->P t.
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
End QbQS.
Module QbQT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QbQR QcH QJ Qaf QT QN QcR Qa2 Qg2 Q5z QaF Qak QaG QQ QG Qaa Qab Qbo Qae Qap Qad QavS Qbn QaU QZ QbG QtW Qdj ProtectedGlobal QU.
Open Scope N_scope.
Definition Yg8M:=match Yjr with|Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq(panLang.Call(Some(None,Some(_,(_,h))))_ _)_))))_)_=>h|_=>panLang.Skip end.
Definition Yg8N:=map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt"].
Definition Yg8O:=check_name(strlit "ev")(check_name(strlit "ev")(YFr(strlit "ev"))(strlit "ceil32"))(strlit "words_of").
Example deposit_keeps_ev:forallb(fun f=>call_global_check(strlit "ev")(enabled Yg8O)(YnD f))Yg8N=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg8P {F}(s t:state 64 F)f args p ls rt child r:code s=Yh ->List.In f Yg8N ->QJ.entry_call s f args p ls rt ->YF s child ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YF t child.
Proof.
intros C Member Enter Active Run;pose proof deposit_keeps_ev as Check;rewrite forallb_forall in Check.
pose proof(YDT s f args p ls rt C Enter)as Eq.
unfold YF;rewrite(YbI _ _(@YbAA F _ _ _(@YbAA F _ _ _(YmU _)))p ltac:(rewrite Eq;apply Check;exact Member)
(set_locals ls(dec_clock s))t r C Run);exact Active.
Qed.
Definition Yg8Q:=panLang.Store(Yfs(strlit "ev")120)(Var Global(strlit "evm_empty")).
Definition Yg8R:=panLang.Store(Yfs(strlit "ev")128)(Const(n2w 0)).
Definition YtH f args:prog 64:=panLang.Call(Some(None,None))f args.
Example deposit_handler_shape:Yg8M=Seq(YtH(strlit "state_restore")[Var Local(strlit "snapshot")])
(Seq(YtH(strlit "refill_frame_state_gas")[])(Seq(YtH(strlit "frame_halt")[Var Local(strlit "err")])
(Seq Yg8Q Yg8R))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma Yg8S {F}(s t:state 64 F)q frame h r:mapped s ->YF s frame ->YH frame ->YhR s(strlit "evm_empty") ->Yo s h ->alignment.aligned 3 h ->w2n h<=w2n Yz ->
(q=Yg8Q \/q=Yg8R) ->evaluate(q,s)=(r,t) ->YaX r ->table_heap_frame s t h h/\globals t=globals s.
Proof.
intros M Child Fr(empty&Empty)Hp Al Max Kind E Flow.
assert(Norm:r=None).
{ destruct r as[res|];[|reflexivity];destruct res;cbn in Flow;try contradiction;destruct Kind as[->| ->];unfold Yg8Q,Yg8R in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;discriminate E. }
subst r;assert(Store:exists off val w,off<=200/\q=panLang.Store(Yfs(strlit "ev")off)val/\eval s val=Some(ValWord w)).
{ destruct Kind as[->| ->];[exists 120, (Var Global(strlit "evm_empty")),empty|exists 128,(Const(n2w 0)),(n2w 0)];repeat split;try lia;assumption. }
destruct Store as(off&val&w&Bound& -> &Read).
destruct(Y8S s t _ _ E)as(_&G&_);split;[|exact G].
destruct(YbK s t _ _ _ _(YdC s _ frame off Child)Read E)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);constructor;try assumption.
- unfold Yo;now rewrite G.
- exact(conj(N.le_refl _)Max).
- now rewrite G.
- now rewrite G.
- intros a A;apply Keep;apply(heap_away_child frame a Fr);[change(w2n Yz)with scratchStart in Max;lia|exact Bound].
Qed.
Import QOv Qbu Q74 QdN Qah Qac Qao QDU.
Definition YDs:=panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yg8M))))
(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")].
Import QbQS.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s/\YF s child.
Hypotheses(M:mapped start)(Fr:YH child)(Empty:YhR start(strlit "evm_empty")).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->YN q f args ->forall s p ls rt r z,reached root start q s ->P s ->YF s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Lemma Yg8T q f args:List.In f Yg8N ->YN q f args ->forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\Ya s(strlit "msg")message) ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->live z.
Proof.
intros Member Here s p ls rt r z At(Ps&Act)Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(Yg8P s z f args p ls rt child r(proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:Yg8J f).
{ unfold Yg8J;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h&Hp&Al&Max).
destruct(Yg8K s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H&A&I).
exact(transfer(set_locals ls(dec_clock s))z h Ms H A I(same s(set_locals ls(dec_clock s))eq_refl Ps)).
Qed.
Lemma Yg8U f args:f<>strlit "create_finish" ->List.In f Yg8N ->Yd0 root start live(YtH f args).
Proof.
intros NotFinish Member;refine(YZR root start live(fun _=>false)(fun g=>bool_decide(g=f))_ M _ _ _ _).
- intros s t Ms E D B(Ps&A);split;[exact(move s t Ms E D B Ps)|unfold YF;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(Yg8T q f es Member Here s p ls rt r z At Live ltac:(contradiction)Enter E Flow).
- cbn[YtH YeN local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma Yg8V q:(q=Yg8Q \/q=Yg8R) ->Yd0 root start live q.
Proof.
intros Kind s r t At(Ps&Ev)E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h&H&A&Max).
destruct(Yg8S s t q child h r Ms Ev Fr(YqU _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm&G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|now rewrite G|exact Ps]|unfold YF;now rewrite G].
Qed.
Theorem Yg8W:forall s r t,reached root start YDs s ->live s ->Ya s(strlit "msg")message ->evaluate(YDs,s)=(r,t) ->YaX r ->live t.
Proof.
assert(SameLive:forall s t,Yl t=Yl s ->live s ->live t).
{ intros s t E(Ps&A);split;[exact(same s t E Ps)|].
change(YF(Yl t)child);rewrite E;exact A. }
unfold YDs;apply(Yg8L root start live SameLive(fun s=>Ya s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(Yg8T YDs(strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl)s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply YbMc.
+apply Yg8U;[discriminate|cbn;tauto].
+apply Yg8U;[discriminate|cbn;tauto].
+apply Yg8U;[discriminate|cbn;tauto].
+apply Yg8V;now left.
+apply Yg8V;now right.
Qed.
End Catch.
End QbQT.
Module QbQU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Definition Yg8X:=List.map strlit["charge_state_gas";"charge_gas";"add_sat"].
Definition Yg8Y:list N:=[64;72;184;192].
Example deposit_helpers_checked:forallb(YbNt(Ydx Yg8X)Yg8Y)Yg8X=true/\
forallb(preserves_key(strlit "ev")4)Yg8X=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbQU.
