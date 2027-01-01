From Candidate Require Import ProofBatch0076 ProofBatch0124 ProofBatch0054 ProofBatch0070 ProofBatch0000 ProofBatch0023 ProofBatch0034 ProofBatch0001 ProofBatch0047 ProofBatch0074 ProofBatch0075 ProofBatch0024 ProofBatch0039 ProofBatch0012 ProofBatch0007 ProofBatch0002 ProofBatch0134 ProofBatch0128 ProofBatch0126 ProofBatch0013 ProofBatch0053 ProofBatch0049 ProofBatch0069 ProofBatch0056 ProofBatch0011 ProofBatch0051 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0006 ProofBatch0003 ProofBatch0046 ProofBatch0029 ProofBatch0055 ProofBatch0021 ProofBatch0020 ProofBatch0132 ProofBatch0072 ProofBatch0036 ProofBatch0045 ProofBatch0064 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0032 ProofBatch0022 ProofBatch0004 ProofBatch0059 ProofBatch0018 ProofBatch0014 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0025 ProofBatch0008 ProofBatch0010 ProofBatch0058 ProofBatch0005 ProofBatch0060 ProofBatch0042 ProofBatch0009 ProofBatch0026 ProofBatch0030 ProofBatch0043 ProofBatch0062 ProofBatch0028 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0061 ProofBatch0063 ProofBatch0071 ProofBatch0019 ProofBatch0067 ProofBatch0080 ProofBatch0104 ProofBatch0090 ProofBatch0118 ProofBatch0119 ProofBatch0114 ProofBatch0125 ProofBatch0079 ProofBatch0129 ProofBatch0077 ProofBatch0078 ProofBatch0133 ProofBatch0087 ProofBatch0113 ProofBatch0095 ProofBatch0085 ProofBatch0105 ProofBatch0115 ProofBatch0103 ProofBatch0120 ProofBatch0127 ProofBatch0131 ProofBatch0083 ProofBatch0094 ProofBatch0092 ProofBatch0084 ProofBatch0093 ProofBatch0123 ProofBatch0091 ProofBatch0122 ProofBatch0121 ProofBatch0082 ProofBatch0081 ProofBatch0100 ProofBatch0086 ProofBatch0096 ProofBatch0097 ProofBatch0089 ProofBatch0112 ProofBatch0130 ProofBatch0088 ProofBatch0116 ProofBatch0117.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QciQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import QfL QcQW Qas Qe2 QT Qag QU Qan Qah QQ Qc1 QK0 QKy QLG Qavn Qac Qai Qaf QJ Qab QciP QcXY QcP QY QN QG Qaz Qcp QhW Qh9 Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem Yiri input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yav s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yav t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=YcQ bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yav u/\account_snapshot s u bs tx)_ _ _ s t addr rv Ms(conj L(conj C(conj Links(Yjc s bs tx))))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W&Snap);split.
+change(Lyt(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Ycc u v Frame W)(Yej s u v bs tx Frame Snap)).
- intros u v key Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(Yen0 bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark) (Ych s u v bs tx Snap(Yirh bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(Yemz bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark) (Ych s u v bs tx Snap(Yirg bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here(Lu&Cu&Live&Snap)Body Time.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Here));exact Nib. }
destruct(YiJ3 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
refine(conj Lv(conj Cv(conj(W Live)(Ych s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp&old&fresh&Ptr&_&Hi&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiaE u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp(proj1 Lu)Ptr ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte _).
intros x Low End;apply(YkW u v x r(YN _ _(proj1 Ms)_ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D(reached_trans _ _ _ _ _ _ At Here)Ptr Hi End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End QciQ.
Module QciR.
Import QcXY QciQ QcP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ Qae QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QKy QxE Qu2 Qfv Qby Qaw QT Qic QaB QbC.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcQW QfL Qcp.
Theorem Yirj input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yav s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yav t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YxI in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(Yiri input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved&Snap).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ Yav mid/\account_snapshot b mid bs tx).
{ destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(Yjc b bs tx))))].
assert(E:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y3N b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
split.
2:{ exact(YiaD b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Group Hp ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte(fun a _=>Keep a)). }
refine(YiJ2 b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W&More);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
refine(conj Lt(conj Ct(conj(Ycc mid t Result W)_))).
exact(Yej s mid t bs tx Result(Ych s b mid bs tx(Yej s z b bs tx eq_refl(Ych s en z bs tx(Yej s s en bs tx eq_refl(Yjc s bs tx))Snap))More)).
Qed.
End QciR.
Module QciS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qcx QcQX Qcgl QfL Qb9 Qas Qe2 QT QU Qan Qah QQ Qc1 QK0 Q65 QVw Qac Qai QJ Qfv Qic QY QN Qau QG Qaz Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation Ytw:= (Yh guestFn_get_code).
  Lemma Yirk {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->YcQ bs pl rows n bo arr tx log buf(Yn0(Yqs bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(YelL s bs pl rows n bo arr tx log buf Group)as(_&Size&Apart).
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&_).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len[Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr G q I b len c k[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k ltac:(left;do 5 right;split;reflexivity)Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in*;unfold YU;lia.
Qed.
Theorem Yirl input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->YcQ bs pl rows n bo arr tx log buf(Yn0(Yqs bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yav t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=Yn0(Yqs bs pl rows n bo arr tx log buf)addr).
destruct(YiJ5 input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor extra nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen) (Yeho _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
apply(Ycc post t Final).
exact(Yiok input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr D Out(reached_trans _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem Yirm input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yav t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(Yirl input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out Site(Yirk s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QciS.
Module QciT.
Import QciO QciR QciS QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qcx Qcgl QfL Qb9 Qas Qe2 QT QU Qan Qah QQ Qc1 QK0 Q65 QVw Qac Qai QJ Qfv Qic QY QN QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem Yirn input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->YcQ bs pl rows n bo arr tx log buf(Yn0(Yqs bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=Yn0(Yqs bs pl rows n bo arr tx log buf)addr).
destruct(Yirj input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor extra nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen) (Yeho _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links&Snap).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
refine(Yej s post t bs tx Final(Ych s code_entry post bs tx(Yej s mid code_entry bs tx eq_refl(Ych s account_entry mid bs tx(Yej s s account_entry bs tx eq_refl(Yjc s bs tx))Snap))_)).
exact(Yirf input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr D Out(reached_trans _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem Yiro input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(Yirn input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out Site(Yirk s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QciT.
Module QciU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QaD Qas Qacp QK0 Q65 QVw Qdw Qau Qae QcC.
Open Scope N_scope.
  Lemma Yirp {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns -> (exists b len,owns b len/\w2n b<=w2n addr/\w2n addr+24<=w2n b+len) ->YcQ bs pl rows n bo arr tx log buf(Yn0(Yqs bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group(b&len&Own&L&R).
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Group)as G.
destruct(YelL s bs pl rows n bo arr tx log buf G)as(_&Size&Apart).
destruct Group as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Rows&_&Bounds).
destruct(Bounds b len Own)as(Lo&_&Hi).
split;[exact G|split].
- intros hp H c k[Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+assert(E:old=os).
{ refine(Yv9 s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(Yv9 s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q(in_or_app _ _ _(or_introl I)))b len x y Own Seg)as[A|A];unfold YU;lia.
Qed.
End QciU.
Module QciV.
Import HostMemory.
Import QciM QtP QlC Qat Q4A QcP QciT.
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
Import QaD QfL Qb9 Qas QT QU Q0d Qaca Qb3 Qan Qah QQ Qba QyJ QLG Qac Qai Qig QacP QJ QaU Qab QciS QciU QY QN QG QF0 Qaz Qavt Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr:=account_snapshot s t bs tx/\ (account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Ycf(YV q)s t).
Lemma target_step_trans sys s u t bs tx arr:target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A&L)(B&R);split;[exact(Ych s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Ych sys s u bs tx Seed A)q Clear b len x Seg Cell) (L Seed q Clear b len x Seg Cell)).
Qed.
Lemma target_step_frame sys s u t bs tx arr:Yj t=Yj u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap&Carry);split;[exact(Yej s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yj t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.
Lemma target_step_earlier sys s t bs tx arr:88<=w2n bs ->account_snapshot s t bs tx ->YLn s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L&Size&End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.
Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->w2n bs<=w2n key ->Yav warmed ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\ evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\ Yav post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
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
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(YGE input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(Yirp ex bs pl rows n bo arr tx log buf msg fence first owns key(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(Yirl input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(Yirn input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P Clear(Yej sys warmed ex bs tx eq_refl Seed) (proj1(Ycc warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(Yej warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl(Ych warmed ex ef bs tx(Yej warmed warmed ex bs tx eq_refl(Yjc warmed bs tx))Snap)). }
2:{ exact(Ycc ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QciV.
Module QciW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb9q Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13 Qb9t Qb9v Qb9u Qb16 Qjy Qb9w Qko.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
      Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\YecM x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End RecordRead3.
End QciW.
Module QciX.
Import panProps.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QtV QaRm Qai3 QuS QtT QvK Qab Qag QU QG QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YccD.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import SourceSemantics.
Lemma Yirq {F}(start owner:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->Ya owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(YcSL start owner cell(proj1 M)Owned Target)as(name&Member&Bind).
destruct(YccE start owner(proj1 M)Owned)as(entry&final&ret&last&At&Run&Frame&OwnerPath&Code&Prefix).
destruct(YdYm start entry final name ret Member M Base At Run)as(ptr&nib&Name&Nib&Al&Nlo&Sp).
assert(Key:keeps_key name YF1 YEb=true).
{ destruct sys_heap_checks as(_&_&_&_&Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
symmetry;exact(proj2(Yaf _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal(@globals 64 F)Frame).
rewrite<-GlobalEq,OwnerKey,Bind in Name;injection Name as<-.
exact Al.
Qed.
Import QciW.
End QciX.
Module QciY.
Import Qau QcXY QcP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qcx QxE QaD QfL QcQW Qb5 Qas QZ Qm6 QU Q0d Qaca Qb3 QacU Qaa Qap QUd QaL QQ Qac Qbr Ql4 QJ Qab Q4A Qdw QMR QY Qavu Qae Qbb Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yirr {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->YdH s child msg ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaV s bs tx msg fence first owns ->Yav s ->evaluate(Yyd,s)=(YdZ false rv,t) ->exists gate ended,reached Yyd s Yf1 gate/\Yj t=Yj ended/\ evaluate(Yf1,gate)=(YdZ false rv,ended) /\ ((Yd7S gate ended gate false rv/\YaV gate bs tx msg fence first owns/\ YgU gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yav gate/\account_snapshot s gate bs tx/\YLn s gate tx) \/exists end_arm key stop warmed fin,reached Yf1 gate Yki warmed/\ evaluate(Yki,warmed)=(None,fin) /\Yj end_arm=Yj fin/\ Ya warmed(strlit "daddr")key/\aligned 3 key/\w2n bs<=w2n key/\w2n key+24<=w2n stop/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ YgU warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yav warmed/\account_snapshot s warmed bs tx/\YLn s warmed tx/\Yd7S gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(YMx _ _ _ _ msg rv(proj1 M) (reached_root _ s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(Ycc s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya6(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YCs s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:YdH gate child msg).
{ change(YdH(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(YJM gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)as[(_&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog(conj Live(conj(Yej s s gate bs tx Frame(Yjc s bs tx))_))))).
intros b len x _ _ _ _;change(memory(Yj gate)x=memory s x);now rewrite Frame. }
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
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yn in H;rewrite Ptr in H;injection H as<-;lia. }
assert(Linked:Yav copied).
{ refine(YiJ2 gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Gate Gc hp stop Ptr Top ltac:(lia)Domain Byte _ Live).
intros x a X _ L;unfold Yn in X;rewrite Ptr in X;injection X as<-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
destruct(YiaG copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) (Ytv hp stop owns Al Room)Linked Tail)as(warmed&fin&Site&Finish&Last&Addr&Tables&Before&Good&Snap&Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(Ych s gate copied bs tx(Yej s s gate bs tx Frame(Yjc s bs tx))_).
refine(YiaD gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Gate Ptr _ Domain Byte(fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:YLn s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold YD in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd))_)).
change(memory(Yj gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last) (conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good(conj(Ych s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End QciY.
Module QciZ.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ Qaa QcF Qdw QN Qat QaT Qae Qa9 QdB QbE Qa0 Qfu QcU QcC Qcp.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma Yirs {F}(s t:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->YaV t bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros(hp&old&fresh&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_)Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Same).
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaL) ->Yl s base(record_offset spec)=Word(Yo r) ->YaT s hp r ->YaT t hp r).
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
assert(Eq:item=r)by(apply(Yba s hp hp item r(YaQ s hp item Ready)(proj1 Tr));congruence).
subst item;apply(Yfc s t hp r Tr Dom Byte).
intros x len a Seg(Lo&Hi).
destruct Ready as(Base&Width&Stride&Contents).
pose proof(Yh1 _ _ _ _ _ _ Contents Base Stride x len Seg)as(_&_&Cap).
destruct(Apart fence(w2n first-w2n fence)x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yic s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists hp,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Keep;[exact Val| |]].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaL q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
End QciZ.
Module Qcia.
Import Q4A QcP QcTl Qaa Qbh QcC Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD Qas Qaw1 QZ Qch Qa4 QacX Q2D Qacr Qaa Qap QQ Qai Qig Qaf QacP QJ QciZ Qdw QN QG Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yer child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma Yirt(s t:state 64 F)p res depth:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")depth)p=true ->reached YaN en p s ->YaV s bs tx msg fence first owns ->YaV t bs tx msg fence first owns ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Yav s ->Yav t/\account_snapshot s t bs tx/\YLn s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
pose proof(YbU(strlit "heap_ptr")_(YbM(strlit "heap_ptr")depth)p Check s t _(YN _ _(proj1 M)_ _ At)Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(Yirs s t bs tx msg fence first owns G New(Cover _ _(or_intror(conj eq_refl eq_refl)))EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Max;unfold YD in Cell;apply OutsideWords;lia. }
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_&_&Bl&_&_&Gr&_).
change(w2n h<=scratchStart)in Max.
refine(Y7Z s t bs tx h os Domain Byte Bl _ _).
+intros i J;unfold Yl;apply OutsideWords;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R&Away).
pose proof(YaQ s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base&_&Str&Rep).
destruct(YcE s h _ _ _ _ Rep Base Str b len Seg)as(_&_&End0).
destruct(Away fence(w2n first-w2n fence)b len(Cover _ _(or_intror(conj eq_refl eq_refl)))Seg);unfold YD in Cell;apply OutsideWords;lia.
Qed.
Theorem Yiru(s t:state 64 F):reached YaN en YpI s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YpI,s)=(None,t) ->Yav s ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yav t/\account_snapshot s t bs tx/\YLn s t tx.
Proof.
intros At G Bound Run Links.
destruct(YeF2 en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns Cover M Ev Cells Fr Link s t At G Bound Run)as(New&C).
split;[exact New|split;[exact C|]].
refine(Yirt s t YpI _ 0 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yirv(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->reached YaN en Ygq s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yav s ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yav t/\account_snapshot s t bs tx/\YLn s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(YeF3 en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New&C).
split;[exact New|split;[exact C|]].
refine(Yirt s t Ygq _ 6 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Low Outside _.
exact(YVG start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End Qcia.
Module Qcib.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcx QaD QfL Qb9 Qas QZ QT Qch Qm6 QU Q2D Qaw Qb3 Qan Qap Qah QaL QQ Qba Qac Qai Qbr Ql4 Qig Q6W QJ QaU Qab QciY QciV Qcia Qdw QY QN QG Qaz Qavu Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yyd post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaN,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Ya post(strlit "msg")msg ->YdH post child msg ->Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan post msg 152 first ->YaV post bs tx msg fence first base ->Yav post ->evaluate(Yyd,post)=(YdZ false rv,resumed) ->Yav ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Yirr post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)as(gate&last&Gate&Exit&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaN dispatch Ygq s ->YaV s bs tx msg fence first base ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),last) ->Yav s ->target_step sys post s bs tx arr ->Yav ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(Yirv dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Ycc last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)| (end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yiru dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep) (target_step_trans sys warmed done_ tail bs tx arr ExtSnap(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Ycc tail end_arm Frame Held)|exact EndSnap].
+change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YC8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YCs tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qcib.
Module Qcic.
Import QciV QciM QciS QcP QciT.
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
Import QaD QfL QcH Qb9 QDF Qas QZ QT Qag Qm6 QU Q2i QoG QFM Qcu Q7f Qan Qaa Qap QpM Qah QaL QQ Qacp Qba Qc1 QyJ Qac Qai Qbr Ql4 Qig QJ QaU Qab QciS Qcib Qdw QY QN Qau Qln QG Qaz Qavu Qavt QbE Qbb Qcp QvB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ false rv,t) ->lower<=clock t -> (forall ptr,Yl s msg 24=Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\ forall nib,FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->Yav s ->Yav t/\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ false rv,end_))in R.
destruct(YGW false YaN s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Before:YgU ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YCs s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al&Sp&Low).
destruct(YGE input ctxt s0 k out YaN s D Out Site)as(owner&nib&B&Nib&Above).
assert(NibE:FLOOKUP(globals ent)YaF=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yj ent))YaF=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(Yirm input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(Yiro input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,YcI ptr 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEs input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yav t/\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Ych s ent ef bs tx(Yej s s ent bs tx(eq_trans En Same)(Yjc s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_&_&_&_&_&_&_&_&_&_&_&_&BsE&TsE&_).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (Yirk ent bs pl rows n bo arr tx log buf ptr(YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi) (YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(Yej sys s ent bs tx(eq_trans En Same)Seed) (proj1(Ycc s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yj ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run ltac:(now rewrite Exit)Cover Message _(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables) (YCs ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)_ FinalTables(Ycc ef post Frame Held)Tail).
all:assert(Observed:forall a,YlO s msg a ->memory post a=memory s a)by(intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbH _ _ _ _ Next).
- unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qcic.
Module Qcid.
Import QciV QcP Qpl Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QZ QT QpM QciX QaH QJ Qawe Qab QciI QfF QN QawH QciH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold Yl in*;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Ymt y x hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros;now rewrite Mem.
+unfold Yl in*;now rewrite Mem in Slot.
Qed.
End Qcid.
Module Qcie.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QZ QU QaM QcZ QaH Q59 Qai QfX QbX Qaf QdR QJ Qbv QBz Qfv QfF QY QN QG QPY Qak Qkd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Parameters SourceSemantics.
Lemma Yirw input ctxt s0 k lower s t frame msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ ((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ybi after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDd input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs)as((tb&_&H168&H152) &L176&_).
split;[|exact L176].
unfold load_table;unfold Yl in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End Qcie.
Module Qcif.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QcH Qc7 QDF QZ QT Qag Qch Qm6 QU Qaca Qacx QacX Q2i Q77 Q2D QoG Qaiq QFM Qaw Qb3 Qacr Qcu QacU Q7f Qacw Qan Qaa Qap Qah QaL QQ QW5 QR2 Qba Qac Qai Qbr Ql4 Qig Qaf QJ QaU Qab QMR QY QN Qau Qln QG QOm Qae QbE Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yirx input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs -> (j=168 \/j=176) ->YgY en(child+n2w j)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg(j-16)=Yl gate msg(j-16) /\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:Y0W j/\ j<>64/\ j<>184)by(destruct J as[->| ->];unfold Y0W;cbn;intuition lia).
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
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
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
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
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
Theorem Yiry input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w -> (j=168 \/j=176) ->YgY en(child+n2w j)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended msg(j-16)=Yl en msg(j-16) /\Yl ended child j=Yl en child j.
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
destruct(Yirx input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep&Held).
split.
{ change(Yl(Yj ended)msg(j-16)=Yl en msg(j-16));rewrite Final,Exit,Z.
change(Yl z msg(j-16)=Yl en msg(j-16));rewrite MsgKeep;unfold Yl;apply Obs.
left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qcif.
Module Qcig.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcif Qbv Qb2 Qakl QaD QDF QZ QT Qch Qm6 QyW Qaw Qan Qaa Qah QFz QaL QQ QaH Qba Qgk QBU Qof Qac Qai Qbr QcHV Qaf QboR QJ QaU Qawe Qab QfF QY QN Qln QG Qais Qae Qby QYM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yirz input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->Ybi s child msg ->Yl post child 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl post msg 32=Word ptr) /\Ybi post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeG1 sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(YhpE input ctxt s0 k s child D(reached_trans _ _ _ _ _ _ Root(YrU s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,YD1 false s finish t(ValWord child) ->Yl finish child 16=Yl s child 16 ->Yl finish msg 32=Yl s msg 32 ->Ybi finish child msg ->Yl post child 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl post msg 32=Word ptr) /\Ybi post child msg).
{ intros finish(z&Site&Eq&Tail)S R Lk.
assert(z=post)by(exact(YdZw sys z post(YN _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(YoC finish post child msg(f_equal fst Eq)Lk)].
destruct Inputs as(ptr&Low&High&_&Field&_).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite<-Field,<-R;unfold Yl;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite<-Height,<-S;unfold Yl;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgY dispatch(child+n2w 168)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgY dispatch(child+n2w j)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yda2 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
- apply Words;cbn;auto.
- assert(O:YgY dispatch(child+n2w 112)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdeD input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(Yl(Yj finish)msg 32=Yl s msg 32);rewrite End;change(Yl ended msg 32=Yl s msg 32);rewrite R32.
change(Yl(Yj dispatch)msg 32=Yl s msg 32);rewrite Frame;unfold Yl;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->Yl finish msg(j-16)=Yl s msg(j-16) /\Yl finish child j=Yl s child j).
{ intros j J.
assert(O:YgY dispatch(child+n2w j)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(Yiry input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm&Wc).
unfold Yl in Wm,Wc|-*.
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Wm,Wc,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168(or_introl eq_refl))as(MA&CA).
destruct(Pair 176(or_intror eq_refl))as(MK&CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybi,load_table;unfold Yl in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End Qcig.
Module Qcih.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcx QaD Qb9 QDF Qas QZ Qad0 QT QU Qcb Qb3 Qan QaG QaL QaH Qba Qof QbB Qai Qawc Qavk Qaf QboR QJ Qawe Qab Qdw QfF QY QN QG Qt5 QbU QciH QYM QvB Qcie QacN Qb2 Qcig Q6W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yis0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->exists after before last packet tx log buf dir floor msg fence first stop,let owns:=Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\Ya after(strlit "msg")msg/\ reached YaA after prepared ready/\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YaV ready bs tx msg fence first owns/\ YgU ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\Yl ready child 16=Word(n2w 0) /\ Yl ready child 112=Word msg/\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl ready msg 32=Word ptr) /\Ybi ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ forall y f z,reached body sys YaA y ->evaluate(YaA,y)=(Some(panSem.Return(ValWord f)),z) ->Ya y(strlit "msg")msg/\Yl ready f 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl ready msg 32=Word ptr) /\Ybi ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(YirY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room&Ext&_).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Root Body)Name Empty Reservation Inputs C Process Tmid)as(other&last0&TailAt&Tail0&_&_&_&Msg&Layout&_&Link&Env&Handle&Recipient&_&Wa&_).
assert(other=y).
{ apply(YQe sys other y(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body TailAt)(YrU other)).
- exact(reached_trans _ _ _ _ _ _ Hit(YrU y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(Yirw input ctxt s0 k lower process mid f msg D Un Pn(reached_trans _ _ _ _ _ _ Root Body)Name(proj1 Empty)Process Tmid)as(a&z0&Open&_&Links).
assert(a=y).
{ apply(YQe sys a y(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body Open)(YrU a)).
- exact(reached_trans _ _ _ _ _ _ Hit(YrU y)). }
subst a.
exact(Yirz input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log(builder buf)fence first D Root Hit U P ltac:(rewrite Run;exact Time)Layout Link Env Recipient(YC8 y bs tx msg fence first _ _ Cover Wa)Order Front Handle Eval Scope(Links(Yd7F process bs tx msg fence first _ Warm))). }
destruct(YeFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeG1 sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaV launch bs tx msg fence first(Qb3.Yai(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgU launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YK7&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZw sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_&_&_&_&Room&Ext&Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg&Height&Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End Qcih.
Module Qcii.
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
Import QawY Qawa Qawb Qg4 QcI4 QU QpM Qap QaG QZ.
Theorem Yis1 input ctxt s0 k sys s t child lower msg target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Yzl sys ->Ya sys(strlit "target")target ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->Yl s child 112=Word msg ->Yl s msg 136=Word(n2w 0) -> (Yl s msg 168=Word(n2w 1) \/Yl s msg 104=Word target) -> (Yl s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists u,caller_path(Ylo "frame_start")Ycj u prepared s/\YkC u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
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
exact(Miss target Target launch(reached_trans _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(Yuu child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qcii.
Module Qcij.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd8 QvB QaD Qdw Qas Qap QaG Qai Qck QaM QY Qab QaH QaB QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QpM Qap QaG QZ Qawd Qawe Qcii QcI4 QYM Qcb Qb9 QfF Qad0 QaD Qawg Qawh Q1X QvB.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yis2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yzl sys ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=Qb3.Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaV head bs tx msg fence first owns/\YgU head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(Ylo "frame_start")Ycj u prepared ready/\YkC u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeG0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeG1 sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaV launch bs tx msg fence first(Qb3.Yai(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgU launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YK7&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZw sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yl ready msg 168=Word(n2w 1) \/Yl ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yl ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(Yis1 input ctxt s0 k sys ready t child lower msg target D(reached_trans _ _ _ _ _ _ Out Sys)Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=Qb3.Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeG3 input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(Y2P _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YYb sys actual head C(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qcij.
Module Qcik.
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
Import QdO QCf QLD QcSk QGq QsY Qb8N QN Qau QVl QcG QBX QaR QnJ Qdw QvB Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yis3(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:YgU s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->YSX s dir fence(dimword 64) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(YeDp s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)as(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(IX:forall b len,YV index b len ->YU b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(YibY s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Yud s hp dir),(YhbR zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
Theorem Yis4(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->owns packet bytes ->w2n msg+176<=w2n packet ->YSX s dir tx(dimword 64) ->YbF s msg ->YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room(h&ps&rs&zs&D&Gap) (A&K).
pose proof M as(_&_&_&_&_&_&_&_&Tf&Fm&_).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:YSX s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold YU in*;left;pose proof(w2n_lt b);lia. }
pose proof(Yis3 s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(YezU s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yzj s bs tx msg fence first owns M)Own Fit Bounded A K)as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&_) &IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qcik.
Module Qcil.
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
Import Parameters.
Import QaB QcA QZ QT Qch QU QgH Qh6 QFX Qaa QbQ Qap Qsh QaG QaM QQ QaH Qbr Qct Qd8 Qab Qaj Qck Qib QN QC2 QA9 QfP Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma Yis5 {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Yl t ev offset=Yl s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 M);apply(Ycr s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[112;168;176] ->YczN t ev rec(ev+n2w i)%w(Yl s ev i)).
{ intros i In;apply(YczP s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply YdI in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma Yis6 {F}(s t:state 64 F)ev:Yx t=Yx s ->Yl t ev offset=Yl s ev offset.
Proof. intro E;unfold Yl;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem Yis7 {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->YkC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl t ev offset=Yl s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&Cur&Empty&St).
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Yl before ev offset=Yl s ev offset/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(Yis6 s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)(Yd8x s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YiU s st ev rec Same Live)as(V&R&B&P).
pose proof(Yis5 st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YYP st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_&Cu&_).
split;[rewrite(Yis6 u before ev(f_equal(@Yx F)Res)),Height;exact(Yis6 s st ev Same)|change(FLOOKUP(globals(Yj before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H&CurB);rewrite(Yis6 last t ev End),<-H.
destruct(YLE _ _ _ _ CurB Tail)as(_& [Same|(_&Safe)]);unfold Yl;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yis8 {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(Ylo "frame_start")Ycj u prepared s ->Yl u ev offset=Yl s ev offset.
Proof.
intros C Fr Gap R Path;destruct(YfS _ _ _ _ _ Path)as(last&Snap&Same).
assert(Max:offset<=176)by lia.
destruct(YXY s last rec C R Snap)as(_&Keep);rewrite(Yis6 last u ev(eq_sym Same));unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End Qcil.
Module Qcim.
Import QnJ Q4A Qau QaR QJE QcP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb9 Qas QZ QT QU Qcb Qb3 Qan QaG QaH Qai Qawc QJ Qawe Qab Qdw QfF QY QN QG Qt5 QbU QciH QvB Qcih QcgH QeF Qaz QcI4 QaU Qcij Qawh Qawg Qd8 QaB Qat QbL Qck QaM QaCw Qcik Qcfk QcYH QBj QcG Qc6K Qb4 Qae Qaf QfP QcQW Qacp Qbb QUd Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb2 Qbv Qaa Qcil QawY Q6W QawZ Qc6G Qct QbXR QazT QbXV QbP Q1X Qah Qac QQ Qa2.
Theorem Yis9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n YG<=w2n bs ->Yzl sys ->exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,let owns:=Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\Ya after(strlit "msg")msg/\ reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\YF launch child/\YkC launch child/\ Ydg launch bs pl rows n bo arr tx log(builder buf)msg fence first/\ reached Ycj launch driver head/\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YaV head bs tx msg fence first owns/\ YgU head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ (YbF head msg/\YbK head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\ Ycs head/\(forall ev,YF head ev ->Ybw head ev 16=0) /\ (forall ev,YF head ev ->Yl head ev 112=Word msg) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl head msg 32=Word ptr) /\ (forall ev,YF head ev ->Ybi head ev msg) /\ (exists ready,reached YaA after prepared ready/\account_snapshot ready head bs tx/\YLn ready head tx/\(Yav ready ->Yav head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
destruct(YioV input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)as(ready&child&rec&fee&Scope& (t&Call) &Fr&Gap& (Ev&Cur&_) &_).
pose proof(YaP _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(Yis0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)as(after&before&last&packet&tx&log&buf&dir&floor&msg&fence&first&stop&J&At&Msg&To&Seen&Output&Both&Geo&Room&Ext&G&Bnd&Zero&Link&Recipient&Links).
rewrite system_incorporate_shape in Both.
destruct(YaG YaY Yn5 _ _ _ eq_refl Both)as(mark&Inc&Mark).
destruct(Yis2 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(_&_&_&_&_&_&_&_&actual&Pa&Q).
destruct(Ycd _ _ _ U P)as(Un&Pn).
set(owns:=Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeG3 input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn(reached_trans _ _ _ _ _ _ Root Scope)Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&head&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(actual=u)by exact(Y2P _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(reached_trans _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(YC8 u bs tx msg fence first owns _(fun b len Own=>or_introl Own)Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables&Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys Ycj u)by exact(reached_trans _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_&_&_&_& (_&Account&_) &_).
pose proof Gu as(h&os&fs&ws&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
assert(Cap:forall hp,Yn u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct(YioK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir _(YicM sys bo arr pl rows n bs cell Prior)D Out Sys U P Time Run Prior Cell At J(reached_trans _ _ _ _ _ _ To Visit)Eval Ac Q Ts Site Cap Account)as(Reads&Warm).
split;[exact(Warm msg Msg)|].
exact(Yis4 head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)Tables Catalog(or_intror(conj eq_refl eq_refl))Room(YibV head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(YhVb input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia)Pu eq_refl V Tc Ac Q Eval Site)as(_&Stack&_).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root V)as Launch.
pose proof(reached_trans _ _ _ _ _ _ Root Scope)as Ready.
pose proof(YN _ _(proj1 M)_ _ Ready)as Cr.
pose proof(YhVU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(Ye8 input ctxt s0 k _ _ ready(strlit "evm_empty")D Ready ltac:(cbn;auto))as Empty.
assert(St:Ya9 ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(YeYt ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(YgN8 ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(YeFw input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)as(en&mid&r&h&final&ret&En&EnFrame&Body&H&HFrame&_&_&Older).
assert(h=head)by exact(YYb sys h head(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ V H)(reached_trans _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Launch)En)as Me.
assert(Se:Ya9 en child rec)by(change(Ya9(Yj en)child rec);now rewrite EnFrame).
assert(Qe:YkC en child)by(change(YkC(Yj en)child);now rewrite EnFrame).
assert(A:YF head child).
{ change(YF(Yj head)child);rewrite HFrame;exact(proj1(YdB5 en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->Yl head child i=Yl ready child i).
{ intros i Slot.
change(Yl(Yj head)child i=Yl ready child i);rewrite HFrame.
change(Yl mid child i=Yl ready child i);rewrite(Yis7 i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(Yl(Yj en)child i=Yl ready child i);rewrite EnFrame.
exact(Yis8 i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->Yl head msg i=Yl ready msg i).
{ intros i I.
destruct(YeFv input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
pose proof Gu as(hp&os&fs&ws&_&_&Cap&_&_&_&Size&Top&_).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Yl;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112(or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr&Low&High&Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold Yl in HighWord,LowWord;unfold Ybi,load_table.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp&os&fs&ws&Ptr&_&Cap&_).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act&Cont&Em&Place).
destruct(Yd8y en mid child rec r(cons(strlit "heap_ptr")nil)ltac:(vm_compute;reflexivity)Me Em Act Cont Fr Gap Qe Body)as(Keys&_).
assert(Ph:Yn head hp).
{ change(Yn(Yj head)hp);rewrite HFrame.
change(Yn mid hp);unfold Yn;rewrite Keys by(cbn;auto).
change(Yn(Yj en)hp);rewrite EnFrame.
change(Yn u hp);unfold Yn;now rewrite Names. }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as R.
pose proof(YpP ready bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)G)as Gr.
pose proof(YpP head bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)Tables)as Gh.
split.
{ refine(Y5z ready head bs pl rows n bo arr tx log(builder buf)msg fence first owns(Yzj ready bs tx msg fence first owns G) (fun b len Own=>or_introl Own) (YbH _ _ _ _ R)(QUd.reached_byte_order _ _ _ _ R)_).
intros a L EndAddr _ _.
destruct(YeFv input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0&_&_&_&_&_&Limit&_&TxRoom&FenceRoom&MsgRoom&HEnd&_).
change(w2n h0<=scratchStart)in Limit.
destruct(YeFv input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
unfold YD in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(YiJ2 ready head bs pl rows n bo arr tx log(builder buf)Gr Gh hp hp Ptr Ph(N.le_refl _) (YbH _ _ _ _ R)(QUd.reached_byte_order _ _ _ _ R)_).
intros h a H0 L K;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YeFv input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold Ybw;change(Yl head child 16)with(Yl(Yj head)child 16);rewrite HFrame.
change(Yl(Yj mid)child 16)with(Yl mid child 16);rewrite(YgN0 en mid child rec r Me Fr Gap Se Qe Body).
change(Yl en child 16)with(Yl(Yj en)child 16);rewrite EnFrame.
change(Yl(Yj u)child 16)with(Yl u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qcim.
Module QC6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QcD Qb9 QES Qev QT Qag Qcb QlO QRo Qan QQ Qai Qaf Qc4 QJ QeF Qla QcYG Qck QfF QY QN QG Qt5 Qae.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key(strlit "ts")YeXS YaA=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key(strlit "bal_accounts")Yht body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
  Lemma YisA {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yin s(fun owner _ _=>Yn s owner).
Proof.
intros Prior hp dir H Name.
destruct(YhaJ s bo arr pl rows n bs cell Prior hp dir H Name)as(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(YEL s(YSW hp) (fun _ _=>Yn s hp)ad _ _(fun _ _ _=>H) (Lists ad I k)).
Qed.
Theorem YisB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->reached YaA after Ycj launch ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->Yn sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yaf _ _ Closed _ _ _ _(YN _ _ C _ _ Tail)tail_ts At))in Ts.
pose proof Prior as(_&_&_&h&dir&_&_&_&_&_& (_&Account&_) &_).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(Yaf _ _(proj1 accounts_key_preserved)_ _ _ _ C system_accounts Tail));exact Account. }
destruct(YicL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir(fun owner _ _=>Yn sys owner)(YisA sys bo arr pl rows n bs cell Prior)D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp&ps&rs&zs& (_&_&_&_&Index&_) &Read&_).
destruct(YeDl after hp dir ps rs Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))).
Qed.
Lemma YCe(start sys:state 64 HostMemory.HostMemory)bs arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body sys ->YdM start sys bs arr ->exists ws item,Yay sys ws item.
Proof.
intros M B Root(hp&ws&item&H& (Low&_) &Cache&_).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qc4.fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&P&_&Hi&Al).
unfold Yn in H;rewrite H in P;injection P as<-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
Qed.
  End QC6.
Module QR3.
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
Import QdO Qb5 QeB QlO Qab Ql7 QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmH Qla QlT QxT Qe9.
Import QJK QsY QCf.
Import QmO QQ.
  Import QbV.
Lemma YisC {F}(s t:state 64 F)dir bound hp top parts records zones ix:Ydp s dir bound ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall c l,YeW s hp dir parts records zones c l \/YV ix c l ->forall a,YD c l a ->memory t a=memory s a) ->Ydp t dir bound.
Proof.
intros(h&ps&rs&zs&Old&Read&Idx&Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Yud s hp dir).
pose proof(YNb _ _ _ _ _ _ Old)as Mini.
assert(Seen:Yr9 s dir(w2n hp)ps req zs ix).
{ exists hp;refine(conj Mini(conj _(conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(Yon _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(Ydw s hp r c l R J)). }
assert(W:forall c l,YeW s hp dir ps req zs c l ->forall a,YD c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YHR _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YPL s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))as(stop&New&_&_&After).
exists stop,ps,req,zs;split;[exact New|].
refine(YhZr s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l(YHR _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qcj Qbp QaP QaH QJ QcXD QfF QN.
Import Qac Qev Qag Qb5 Qb7 Qe9 QgQ QeB Qae Qau QQ Qab Qoo Ql7 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")Yht)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Yht YR=true/\ forallb(entry_ok(Yag false)Yht)(functions guestAst)=true/\ keeps_key(Yag false)Yht YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qtx QkD Q6T Qla QlT QxT QdO.
Lemma YWH {F}(s t:state 64 F)dir bound:Yj t=Yj s ->Ydp s dir bound ->Ydp t dir bound.
Proof.
intros Frame(hp&ps&rs&zs&D&Keep).
exists hp,ps,rs,zs;split;[exact(YuX s t hp dir ps rs zs Frame D)|].
change(YhZq(Yj t)hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.
Lemma YisD {F}(s:state 64 F)dir bound tx:Ydp s dir(Yc0 bound tx) ->Ydp s dir bound.
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(YEL s _ _ ad _ _(fun p l(Q:Yc0 bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.
  Theorem YisE {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:mapped s ->YfH dir lo ceiling owns s ->YiZS Live s dir ceiling lower lo owns ->Ydp s dir bound ->forall x,live_history Live s x ->Yam Yap x=true ->lower<clock x ->Ydp x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(YWH s(Ydf s)dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(YAO Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)Cover)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_&Name&Ready) &Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yn in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M(Yck s a Prefix))as Ma.
destruct(YiZR a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct directory_checks as(C&K&I&J).
exact(YisC a b dir bound hp top parts records zones index(IH On Early)Dir Name Ready Ma Pt Grow D B(Yao _ _ C(YR,dec_clock a)(proj1 Ma)K _ _ Run) (Yao _ _ I(YR,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End QR3.
Module Qcin.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb55 QzU.
Import QaD Qb9S QnJ QfJ Qas.
  Lemma YisF {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YesC x log fence(w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
refine(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior(YS bs pl rows n bo arr tx log builder fence first)fence(w2n first-w2n fence) (fun _=>False)Live(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) (or_intror(conj eq_refl eq_refl))_ ltac:(intros;contradiction)ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&E).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(R&Apart).
assert(q=r)by exact(Yba x hp h q r R Ready E).
subst q;exact(Apart fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Lemma YisG {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->YLa x y log ->YbF x msg ->YbF y msg.
Proof.
intros(_&_&_&addr&lo&prior&Low&State&Floor&Gap)Pass Warm.
pose proof(YisF x bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior State)as Group.
destruct State as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_&_&_&_&_&_&_&Bounds) &_).
pose proof(proj1(Bounds fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,Yn x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
refine(Ysb x y msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p I;apply(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)Base ltac:(lia)Below Group)).
unfold YD in*;lia.
Qed.
End Qcin.
Module Qcio.
Import Q6T Qm2 QBj QpH.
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
Import QfL Qup QbqG Qas Qdv Qa3 Qcj Qbp QaP QQ QaH Qac QJ Qab QgQ QfI QfJ Qm2 QN Qcp Q7R.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcin QcYJ Qlj Q1a QBs QnJ Qaa Qau FrameIterationWork.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YisH(head:S)msg high:=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->high+1<clock y ->YbF x msg ->YbF y msg.
Lemma YisI(head:S)msg high:YisH head msg high ->YbF head msg ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->high+1<clock x ->YbF x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut(IH On ltac:(lia))).
Qed.
Lemma YisJ(head last:S)ret high bs pl rows n bo arr tx log buf msg fence first floor(Live:S->Prop):mapped head ->YbW bs tx log bo arr floor ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->YisH head msg high ->YbF head msg -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->high<=clock x ->live_history Live head x/\Yav x) -> (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->YbF last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(Yh3K head last ret(proj1 M)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Hist&Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x(ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames&Store).
pose proof(path_mapped _ _ _ _ M(Yck head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Frame).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(YicQ mid ep bs pl rows n bo arr tx log buf msg fence first frames floor Mid Geo(Ycc x mid Frame Links)St Epi)as(_&_&_&_&Groups&_).
assert(W:YbF mid msg).
{ change(YbF(Yj mid)msg);rewrite Frame;exact(YisI head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(YisG mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold YbF;rewrite(f_equal(@memory _ _)End:memory last=memory fin),(YO6 ep fin Root);exact Order.
Qed.
Lemma YisK(last tailfin before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj tailfin=Yj last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF last msg ->YbF before msg.
Proof.
intros(_&_&_&Write&_)End Room Size Warm.
refine(Ysb tailfin before msg ltac:(pose proof(w2n_lt stop);lia)_ _).
- intros a H;apply Write;intros i Small E;subst a;unfold YD in H.
rewrite Yq in H by(pose proof(w2n_lt stop);lia);lia.
- change(YbF(Yj tailfin)msg);now rewrite End.
Qed.
End Qcio.
Module Qcip.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QU QaF FrameIterationWork QQ QaH Qac Qb4 QJ QcG QkS QN Qby Qcp.
Import Qbp Qb7 QaP Qa3 QbS QkJ QaC Qct Qaf Qab Qap QgQ Qlj Qcj Qa9 QdO Qat Qte QcTc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import Qcio Qcin Q1a QcYJ QfJ Qdv QnJ Qm2 Qdz Qas Qgl QfD QsB.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YZG(s:state 64 F)lower:=forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->forall frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->YbF ep msg ->YbF b msg.
Definition YisL(s:state 64 F)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->YbF b msg.
Theorem YisM(s:state 64 F)high:let lower:=high+1 in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->YbW bs tx log bo arr floor -> (forall a,Yd4 L s a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->YZG s lower ->YisL s lower ->YisH s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History&Old).
destruct(Heads y(prefix_next s pre y Prefix On0 Iter)On ltac:(lia))as(_&Next).
assert(Gf:forall x y0,Yj y0=Yj x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(YgR x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yj y0=Yj x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y0)ev rec);now rewrite E]]]]. }
destruct(Yfo _ On0)as(w0&Guard0&NZ&Pos0).
assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiR0 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:Yd4 L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
assert(Orig:Yd4 L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _(conj Frame History))));lia).
destruct(Storage mid Orig)as(frames&Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:YbF mid msg)by(change(YbF(Yj mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(YeuV mid fin Done End)as(ep&_&Epi&Exit).
destruct(YicQ mid ep bs pl rows n bo arr tx log buf msg fence first frames floor Mm Geo(proj2(proj1 LM))Head Epi)as(_&_&_&_&Groups&_).
pose proof(YisG mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(YbF fin msg).
destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*unfold YbF;rewrite(YO6 _ _ Root);exact Wep.
*exact(Child mid fin Site Done End Cut Origin LM(Lf(YcX(dec_clock pre)fin(strlit "done"))fin eq_refl Next)frames Head ep Epi Kind Path Arm Wep).
+set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
change(YbF out msg).
destruct(classic(Ye6 a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_&_&_&Msg&Bound&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
apply(Ysb a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p[_ Hi];apply W;lia.
*assert(Edge0:YyB L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yku(dec_clock pre)out pc)out eq_refl Next)Warm).
Qed.
End Driver.
End Qcip.
Module Qciq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaF FrameIterationWork QQ QaH Qac Qb4 QJ QcG QN Qby Qcp.
Import Qbp QaP Qa3 QY Qab Qap QgQ Qlj Qcj Qa9 QdO Qat.
Import SourceSemantics.
Import HostMemory.
Import Qcd1 Qdv Q1E QbW1 QbW6 Qf3 QG Qgn Qag Qa6 QazD Qyf Qaz Qbz QbEZ QgP Qte.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Import HostMemory.
Import Qcd1 Qdv Q1E QbW1 QbW6 Qf3 QG Qgn.
Import Qcd2 QcSX QfY QeJ Qmg BBCopy QhK Qai Qan QfW.
Import QdN QcLP QbOy QbBR QbJ Qb1 Qaw Qbu QbD Qar Qcc Qte.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcip QnJ QcKt.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YisN(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->YbF b msg.
Definition YisO(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->YIE(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->YbF b msg.
Theorem YisP input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=w2n tx ->YkT head lower L -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->YisN head lower ->YisO head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yf2))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Yoi))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaC pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YOq(Yj a)ev rec l)by(rewrite Eq;exact(Yfzy pre ev rec tail l Fr Inv)).
pose proof(Yi23 pre a ev msg _(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(YHX start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Yme start pre Yce lower M(Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ a)by(change(YZ(Yj a));now rewrite Eq).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHI a ev l hp(fun x=>w2n x+8<=w2n msg+176)).
{ change(YOq a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi3T start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[_ Hi];exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHX start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiNF input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia.
Qed.
Theorem YisQ input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yis start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YisO s lower ->YisL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor)Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ylf op))as[Ar|Ar].
{ destruct(YgKP input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgKF start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgBh a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YM5 input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[unfold YWy;lia|lia].
Qed.
End Regions.
End Qciq.
Module Qcir.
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
Import HostMemory.
Import Qcd3 QcKJ QcSG.
Import QZ Qan Qcd4 Qcd5.
Import QdN QfL QeJ Qf3 Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QmE QaP QaH Qbu QhV Qai Qb4 QoY Qct QJ Qab Qaj Qcd0 Qcd6 Qlj QhK QgQ Qk4 QcG QkS QY QN Qau Qat QG Qa2 Qcp Qad.
Import Qzs Qaz.
Import Qmg BBCopy QbD.
Import Qdl QjV Qim Qi4 QaD QTe Qap Qte Qciq QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YisR(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->w2n op<>93 ->YbF b msg.
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->YisR head lower ->YisN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key(Bl&End&Gap&Arr&Floor)Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold YD;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
Definition YisS(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->YbF b msg.
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall ev,YF head ev ->Ybw head ev 16=0) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->YisS head lower ->YisR head lower.
Proof.
intros D start U P Sub Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16).
{ intros ev Active;destruct(YerX a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybw a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybw,Yl in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yu6 a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Missing].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YD c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YD;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(Yfh bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exact Watch.
Qed.
Definition YisT(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->YbF b msg.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->YkT head lower L -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->YisT head lower ->YisS head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->YeD a).
{ intro Code;exact(proj1(YHX start a pre CodeStart(reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YD c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YD;lia]. }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Copy BufA(reached_trans _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End Qcir.
Module Qcis.
Import Qe5 QaR.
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
Import HostMemory.
Import Qcd3.
Import Qcd4.
Import QdN QfL QeJ Qf3 Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QmE QaP QaH Qbu QhV Qai Qb4 Qct QJ Qab Qaj Qcd6 Qlj QhK QgQ QcG QkS QY QN Qau Qat QG Qa2 Qcp.
Import Qzs Qaz.
Import BBCopy QbD.
Import Qlp QfJ Qcd9 Qdl QjV Qim Qi4 QaD QaR Qtw Qah QeK Qap Qte QdL Qciq QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcir Qau.
Definition YisU(msg p:word 64)(n:N):=p=msg/\n=176.
Lemma YisV {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first(YisU msg).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Own.
pose proof(Bounds _ _ Own)as(Min&_).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[-> ->];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l[-> ->]P].
pose proof(Ap _ _ c l Own P);unfold YU in*;lia.
Qed.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YisW(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->YbF b msg.
Theorem YisX input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->Yjv head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->Yqx start(lower+1) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,Yd4 L head a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->YisW head lower ->YisT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_&_&_&_&_&Ready&_).
pose proof(Yik4 start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:Yd4 L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Missing].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YisV a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yga(YisU msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(YisU msg)D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live)) (Yfh bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage Reg Away ltac:(intros p len0[-> ->];right;lia)Sponge(YeA b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)msg 176 addr(conj eq_refl eq_refl)ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(YvM input ctxt s0 k a bs tx log D(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)Bs Ts Jname Fit).
Qed.
End Regions.
End Qcis.
Module Qcit.
Import Qe5.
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
Import HostMemory.
Import Qcd3.
Import Qcd4.
Import QdN QfL QeJ Qf3 Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QmE QaP QaH Qbu QhV Qai Qb4 Qct QJ Qab Qaj Qcd6 Qlj QhK QgQ QcG QkS QY QN Qat QG Qa2 Qcp.
Import Qzs Qaz.
Import BBCopy QbD.
Import Qcd8 Qlp QfJ Qdl QaD Qap Qte Qciq QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcir.
Import Qcis.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YisY(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->YbF b msg.
Theorem YisZ input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,Yd4 L head a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->YisY head lower ->YisW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:Yd4 L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
pose proof(YisV a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yga(YisU msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA(proj1 Storage) (YisU msg)Away ltac:(intros p len0[-> ->];lia) (YisU msg)Reg msg 176 addr(conj eq_refl eq_refl) (conj eq_refl eq_refl)ltac:(lia)WordIn).
Qed.
End Regions.
End Qcit.
Module Qciu.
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
Import HostMemory.
Import Qcd3.
Import Qan Qcd4.
Import QdN QeJ Qas Qdv Qb1 QaF FrameIterationWork Qa3 QaG QmE QaP QaH Qbu Qai Qb4 QJ Qab Qaj Qcd6 Qlj QhK QgQ QcG QN Qat QG Qa2 Qcp.
Import Qaz.
Import Qmg BBCopy.
Import QfJ Qdl Qim QaD Qap Qte QdL Qciq QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcir.
Import Qcis QdN QeJ QcE Qb1 QaF Qa3 Qap QaG QmE Qgv QaP QaH Qb4 QJ Qaj Qcit Qte Qlj QgQ QdL QcG QN Qat QG Qa2 Qcp.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition Yisa(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->List.In(w2n op)Ypd ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->YbF b msg.
Definition Yisb(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s Yz a ->eval a Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg -> (forall ev,YF a ev ->0<Ybw a ev 16) -> (forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yt9 a ev rec) ->YbF b msg.
Theorem Yisc input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,Yd4 L head a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall ev,YF head ev ->Ybw head ev 16=0) ->panSem.code start=Yi ->YkT head lower L ->Yqx start(lower+1) ->Yisa head lower ->Yisb head lower ->YisN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(Qcir.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D Sub Site Key Bounds Active _).
refine(Qcir.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(Qcir.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Code Fuel Active _).
refine(YisX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(YisZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_&_&Ready&_).
assert(Heads:forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yb4 start x)by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yik4 start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold Yf2 in Writer;unfold Yoi in NotLog;unfold Ypd.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qciu.
Module Qciv.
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
Import HostMemory.
Import QaD QfL Qdl Qas Qb1 Qa3 QaG QbD QaP QaH Qbu QhV Qai Qb4 Qct QJ Qab Qaj Qcfs Qlj QhK QgQ QfI QcG QkS QY QN Qau Qat QG Qaz QkK Qcp QdN QmE QaF QQ Qte Qq7 Qqi Qaw Qah Qcg0 Qa2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qciu QnJ.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition Yisd(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->YbF a msg -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->YbF b msg.
Theorem Yise input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->w2n arr+128<=w2n tx -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->Yisd head lower ->Yisa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Ypd in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YyV a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Yvk start a lower M(Qaw.Yaa _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YD;lia].
Qed.
End History.
End Qciv.
Module Qciw.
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
Import HostMemory.
Import Qq7 QT Qqi Qaw FrameIterationWork Qap Qah QQ Qcg8 Qcg1 QcJ Qa2.
Import QaD QfL Qdl Qas Qdv Qb1 QdM Qa3 QbJ QaG QbD QaP QaH Qbu QhV Qai Qb4 QoY Qct QJ Qab Qaj Qcfs Qlj QhK QgQ Qk4 QjV QfI Qim Qi4 QcG QkS QY QN Qat QG Qaz QkK Qcp Qcg9 QcgF QkB Qco.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcgG Qciv Qcis QnJ Qcg8.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yisf input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbI start lower ->YbW bs tx log bo arr floor ->Yjv head msg owns ->w2n(YE bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->Yisd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
pose proof(YisV a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YyV a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(Yvk start a(lower+1)M(Qaw.Yaa _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Missing].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid&Cr&Warm&_).
destruct Byte as[Kind|Kind].
{ pose proof(YioT start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&Arr&_).
exact(history_paid_dispatch_word(YisU msg)msg 176 addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(Yfh bs tx msg fence first pre a ev Eq Target)Jname Fields Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
}
pose proof(YioU input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&Arr&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word(YisU msg)msg 176 addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(Yfh bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybx;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YyC a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybx|exact Ra].
Qed.
End History.
End Qciw.
Module Qcix.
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
Import HostMemory.
Import QaD QfL Qp2 Qdl Qas Qdv Qb1 QdM Qa3 QbJ QaG QbD Qzs QaP QaH Qbu Qhb QhV Qai Qb4 QoY Qct QJ Qab Qaj Qlp Qcfr Qcfs Qlj QhK QgQ Q5b Qk4 QjV QfI QfJ Qim Qi4 QcG QkS QY QN Qat QG Qaz QkK Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qciu Qcis QnJ Qe5.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yisg input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->Yjv head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) ->Yisb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Missing].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YisV a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yga(YisU msg)a).
{ intros wc it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Ysb a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_destruct_head(YisU msg)msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (Yfh bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned)Storage Reg Away(fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl)WordIn ltac:(lia)).
Qed.
End History.
End Qcix.
Module Qciy.
Import Qgn QfI.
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
Import HostMemory.
Import Qcd3.
Import Qan Qcd4.
Import Qas Qdv FrameIterationWork Qa3 QaG QaP QaH Qbu Qai Qb4 QJ Qab Qcd6 Qlj QhK QgQ QcG QN Qat QG Qa2 Qcp.
Import Qaz.
Import Qmg BBCopy.
Import QfJ Qdl Qim QaD QQ Qap Qciq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcir.
Import Qcis Qa3 Qap QaG QaP QaH Qb4 QJ Qcit Qlj QgQ QcG QN Qat QG Qa2 Qcp Qciu Qciv Qciw Qcix Qcip QbL QcJ QfJ Qcft Qcd2.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yish input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,Yd4 L head a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall ev,YF head ev ->Ybw head ev 16=0) ->panSem.code start=Yi ->YkT head lower L -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) ->YbI start lower ->mapped start ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n arr+128 ->YisL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(Ycd _ _ _ U P)as(Uplus&Pplus).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof Bounds as(_&_&_&Arr&_).
refine(YisQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(YisP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Low PL)Arr Fuel Active _).
refine(Yisc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(Yise bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(Yisf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(Yisg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qciy.
Module Qciz.
Import QeU QcWu QazI.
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
Import Qbt QbOs QT QU QQW QcK Qmt Qap QaG QbRp QaV QQ QdF Qaq QJ Qne QcG QN SiteTracker Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import SourceSemantics.
Import QaD QfL QbZ Qas QbQ QhV QTe QkM Qaz QaT.
Import QbBP QcG QaJ Qat Qau QQ QG QN QJ Qac Qaq SiteTracker QU QcK QZ Qap QaQ QT.
Open Scope N_scope.
Import QaG Qmt QRk QbBQ.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Import QcXN QXj QcWu QcWv QhD QbP QeU QazI QkM.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma Yisi(pre en x z:state 64 HostMemory.HostMemory)child rec parent prev kind message rest site args body ls rt r:mapped en ->empty_word en ->Ytb pre en child rec parent prev kind message rest -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav call -> (forall ev,YF x ev ->YH ev ->~YeuH call ev ->YiYI bs tx msg fence first x ev) ->forall watch,YD msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn(_&_&_&_&_&_&Low&Placed&High&Ev&Cur&Slot&_)Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(Yse _ _ _ _ _(Y8 _ _ _ _ Lex)EmptyEn).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydt).
{ destruct(Yg7t en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg7u en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 en ds P);exact Ev.
- split;[unfold Ya;rewrite(YW2 en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch&Actual& ->).
destruct Here as(_& <-).
destruct(YcD x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yff x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya0 call x bs tx msg fence first eq_refl _(Yen call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yu6 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YIA call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydt x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(YeuH call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_&_&_&_&_&_&MF&FH&_).
exact(proj2(proj1(YeuI call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold YD in Cell;lia)).
- refine(YiZf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet parent Actual Placed Nonempty)L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qciz.
Module Qcj0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT Qdv QUD QKg QzU QaV QQ Qac QdF Qaq QJ QcWo Qb9T QcG QN Qau Qae Qak Qadn Qcp.
Open Scope N_scope.
Import alignment.
Import Qcin.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbK s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Theorem Yisj root:mapped entry ->YbW bs tx log bo arr floor ->YiXu entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->forall q args s body ls rt r z,reached root entry q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns/\Yav call ->forall p,YD msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links)p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCx call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_&address&prior&Live&Floor).
destruct(Y6t call z _ Ev)as(last&W&_& ->).
destruct(YNj call last bs pl rows count bo arr tx log buf address msg fence first floor Ms Links Bounds(YXP call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
pose proof(YisF call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior Live)as Group.
assert(Below:forall top,Yn call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(Yn call hp)in H;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_&_&_&_&_&_&_&Bs&Tx0&_);lia).
exact(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)L ltac:(lia)Below Group)p ltac:(unfold YD in*;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QcK QbQ QaV QQ QdF QJ Qne Q7Q QcG Qaru QN Qau Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Lemma Yisk(x z:state 64 F)args body ls rt r watch:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YiN7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold YiN7 in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev&Active&Placed&Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_&TF&FM&_);lia. }
refine(proj2(Yg6s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qaru.Ye2v x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6r bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.
End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qas Qgl Qdv QcK Qb3 Q2V Qcs QbQ QbP QaV QQ Qac Qaq QJ QcWo QcWp QcWn QMd QcKb Qne QcKc QcG QY QN Qau SiteTracker QG Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import QcWq.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem Yisl initial(ep en:state 64 F)lower watch:mapped initial ->reached QG.entry_call initial Ygx ep ->mapped ep ->reached Ygx ep Qcs.finish_body en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbW bs tx log bo arr floor ->YiXu ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx ->YGc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx ->Yi10 en bs tx msg fence first ->YD msg 176 watch ->YiXx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->YiXs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+exact(YiXv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(Yisj ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:YiN7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0z en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(Ybz _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiN8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns initial site x body ls rt f args o y lower M0(reached_trans _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(Yse _ _ _ _ _ At Empty)Enter Body End(Yi0w ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx body _ Inside All)Other R).
+exact(Four site f args x body ls rt o y(YiXy f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qcj0.
Module Qcj1.
Import QaP Qbp Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD QfL Qas Qgl Qdv Qb3 Qcs QzU FrameIterationWork QQ QaH Qac Qb4 QJ Qab QcSc QcSh QcSm QcSj QcSk QkD Qlj Qne QfJ QcJ QcG QkS QN Qau Qcp.
Import QnZ QcWn QcKc QbP QbQ QY QcWq QcWo QcWr QMd QcWs QMm QG QaG.
Import QcWt SiteTracker.
Import Qaz QcWu Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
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
Import QaD QfL Qup QXj Qas Qgl Qdv Qcs FrameIterationWork Qa3 QaP QQ QaH Qac Qb4 QJ Qab QcSh QcWv QkD Qlj Qne QcKc QhK QgQ QfI QfJ QcG QY QN Qau Qcp.
Import QcX9 QcXA QG Qan Qb3 QcXB Qap QMd Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcWv Qciz Qcj0 Qcip QnJ.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yism start s lower sel:mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybo a ->YbC a log ->YGc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 -> (forall en,reached driver s Qcs.finish_body en ->YbC en log ->forall p,YD msg 176 p ->YZ7 Qcs.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbW bs tx log bo arr floor -> (forall a,Yd4 L s a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel -> (forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YfH dir(w2n arr+128) (w2n tx)sel x) ->YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads a b At Done E Cut Origin(Ga&Sa)Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0&os&fs&ws0&Ptr&_&Max&BL&TF&FM&MF&FH&_).
pose proof Bounds as(_&_&_&ArrTx&_).
assert(Read:YfH dir(w2n arr+128) (w2n tx)sel a).
{ destruct Origin as(pre&Past&On&Tick&Same&Hist).
exact(Yo8 _ _ _ _ pre a Same(Reads pre Hist On ltac:(lia))). }
refine(Ysb ep b msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p Cell.
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover _ _(or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:YD fence(w2n first-w2n fence)p)by(unfold YD in*;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:Yd4 L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(Y7j _ _ _ _ _ Read)as Keep.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:Yks a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(YiNz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(YiO5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiO7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max1&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max1;unfold YD in Cell;lia. }
refine(YiNY ep b p lower(YI _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(YgR ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|exact(Ycc ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi12 start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(YiXt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p(path_mapped _ _ _ _ Ma ToEn) (Yse _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:YiXu ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiY3 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiY4 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed0(Yfey ep site call eq_refl(@YiYF HostMemory.HostMemory ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:YbC a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0w a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo Ygx ep Path(Publish a At Names))as All.
refine(Yisl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(Yse _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Y8 _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(Yisk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room ltac:(unfold YD in Cell;lia) (Yse _ _ _ _ _(reached_trans _ _ _ _ _ _ ToEn Reach)Empty)Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(YiYH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o fence(w2n first-w2n fence)p Mx Own WordIn Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*assert(Create:YiYL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(YiZ3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _ Ma ToEn) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room ltac:(unfold YD in Cell;lia)_).
refine(history_set_code_word start en lower Qcs.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p M0 Addr(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At ToEn))Sponge Floor0 Arr ltac:(unfold YD in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn)))Cover _).
intros wide Sub.
pose proof(Yl8 Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)ToEn Names)as Je.
refine(history_code_updates Qcs.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p(path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I))Bounds Je ltac:(split;reflexivity)Room fence _(Sub _ _ Own)ltac:(lia)WordIn _).
intros more Next.
exact(Words en(reached_trans _ _ _ _ _ _ At ToEn)Je p Cell more(fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*pose proof(YpL pre a en(Ynq pre a Same) (YpL a ep en Protected(Ynq ep en Entry)))as High.
destruct(Y0N start pre ep en Bank Kind Entry High)as(child&rec&parent&prev&tag&pm&rest&Chain).
refine(Yisi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns pre en x y child rec parent prev tag pm rest site args body ls rt o(path_mapped _ _ _ _ Ma ToEn) (Yse _ _ _ _ _ ToEn Empty)Chain(fun u l I=>Cover u l(or_introl I))ltac:(lia)Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qcj1.
Module Q9P.
Import Qcek Qceo Qcep Q60 Qne Qq1 QoF QqG Qoz QtP Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT Qj5 Qa3 Qbp QaP QQ QaH QJ Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF QN Qa2 Q0O QnZ.
Import FrameIterationWork.
Import Qcd4 Qcd1 Qcd2 Qcd3 Qat Qcd6 Qcfl QcWv Q60 QfI QcXB Qau Qcs Qcft Qcfs Qcg1 Qcg9 QcgG Qae.
Open Scope N_scope.
Import QlT.
Local Opaque evaluate Yi guestAst.
Import QhK QhO QcZT.
  Definition YvY(sys start finish:state 64 HostMemory.HostMemory)bs tx arr:=forall q,target_clear sys bs tx arr q ->forall c len,YV q c len ->w2n arr+128<=w2n c ->forall a,YD c len a ->memory finish a=memory start a.
Import Q7L QkS Qk3 Qlj Qaa Qab Qae QQ.
Lemma Yisn(last tailfin before:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(stop:word 64)owns:mapped last ->Yj tailfin=Yj last ->w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->owns reservation(w2n stop-w2n reservation) ->YbK last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->YnC before bs pl rows n bo arr tx log buf ws dir floor reservation(w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R(_&Dom&Byte&Write&Keys).
destruct(YgR last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables&Packet).
pose proof Tables as(hp&_&_&_&H&_).
assert(Mt:mapped tailfin)by(change(mapped(Yj tailfin));now rewrite End).
refine(Yen6 tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns reservation(w2n stop-w2n reservation)Mt Packet H _(N.le_refl _)Tables Owned Room _ _ Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite Yq in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.
Import Qcip Qciy Qcj1.
End Q9P.
Module Qcj2.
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
Import Parameters.
Import alignment.
Import QN QT Qad Qae QJ QaQ Qau QHH QZ7 QWO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q0p Qxp.
  Definition YBW(R:word 64->N->Prop) (packet:word 64)b len:= (R b len/\ len<>96) \/ (b=packet/\ len=96).
Lemma Yiso {F}(s t:state 64 F)hp top R old packet:Y8X s hp R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yn t top ->aligned 3 top ->w2n top<=w2n Yy -> (forall l,R l 24 ->forall a,YD l 24 a ->memory t a=memory s a) ->Y8X t top(YBW R packet)packet.
Proof.
intros(Below&Data&Apart&Formed&Old&_)New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L&_&H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,YLA t packet l d u c 40/\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d&u&c&List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_&_&L).
destruct(Below d _ Hd)as(_&_&B).
destruct(YeHo s t old l d u c ltac:(lia) (fun i I=>Keep l Hl _(YeHp l i I ltac:(lia)))List)as(V&U&C&W&Gap&_).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold YdUm;lia. }
unfold Y8X.
refine(conj _(conj _(conj _(conj _ _)))).
- intros b len[(H&_)|(-> & ->)];[destruct(Below b len H)as(A&B&C)|];lia.
- intros l d u c[(H&_)|(_&Bad)]List;[|discriminate].
destruct(Lists l H)as(base&used&slots& (V&_) &D).
destruct List as(V0&_&_&_&_&_&_&Width).
destruct(Below base _ D)as(_&_&End).
pose proof(w2n_lt Yy)as Max.
destruct(YeHi t l base used slots d u c V V0 ltac:(lia)ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j[(B&_)|(-> & ->)] [(C&_)|(-> & ->)].
+exact(Apart b k c j B C).
+right;left;destruct(Below b k B)as(_&_&L);lia.
+right;right;destruct(Below c j C)as(_&_&L);lia.
+left;auto.
- intros l[(H&_)|(_&Bad)];[|discriminate].
destruct(Lists l H)as(d&u&c&List&_);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End Qcj2.
Module Qcj3.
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
Import Parameters.
Import alignment.
Import QN QT Qad Qae QJ QaQ Qau QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QR8 QqU.
Import Qcj2 Qks Qfu Qat.
  Definition Yisp(rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):= (exists l,R l 24/\YD l 24 a) \/ (exists ad r,rows ad r/\(a=ad \/exists c k,YV r c k/\YD c k a)).
Theorem Yisq {F}(s t:state 64 F)hp top rows R old packet(X:word 64->N->Prop):YeIO s hp rows R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yn t top ->aligned 3 top ->w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yisp rows R a ->memory t a=memory s a) ->YeLR X top rows(YBW R packet) ->Yd6 X t t top rows(YBW R packet)packet.
Proof.
intros((Rows&Pairs) &Regions)New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj(conj _(conj Sep _))_).
- assert(Old:YeIN t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name&In& (Width&Row&Apart&Owned) &Rest).
assert(Same:forall c k a,YV r c k ->YD c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(Yfc s t hp r Row Dom Byte Same) (conj Apart(Y0q s t hp r _ _ Row Dom Same Owned)))). }
refine(YeIP t t hp top rows R _ Old ltac:(lia)eq_refl eq_refl(fun a _ _=>eq_refl)_ _).
+intros b len[(H&_)|(-> &_)];auto.
+intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(Yiso s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End Qcj3.
Module QIe.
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
Import Parameters.
Import alignment.
Import QN QT Qae QJ QaQ Qau QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QR8 QqU.
Import Qat.
Import Qcj3 QMF QaR Qa9 Qau.
Import lemmas.
Import ListNotations.
Definition Yisr(rows:word 64->table_instance->Prop) (R:word 64->N->Prop)p len:= (R p len/\len<>96) \/exists ad r,rows ad r/\((p=ad/\len=24) \/YV r p len).
Lemma Yiss rows R a:Yisp rows R a ->exists p len,Yisr rows R p len/\YD p len a.
Proof.
intros[(l&H&C)|(ad&r&H& [->|(p&len&Part&C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold YD;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.
Lemma Yist {F} X(origin s:state 64 F)hp rows R out:Yd6 X origin s hp rows R out ->forall p len,Yisr rows R p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros(((Rows&_) &Sep&_) &Below&_)p len[(H&Ne)|(ad&r&H&Case)].
- destruct(Below p len H)as(A&B&C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_&_&_&Clear&_);exact(Clear p len H).
- destruct(Rows ad r H)as(_&_& (_&Tr&_) &_&A&End).
destruct Case as[(-> & ->)|Part].
+refine(conj A(conj(N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj2(Clear ad r H)).
+destruct(YCN s hp r p len Tr Part)as(L&W&B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj1(Clear ad r H)p len Part).
Qed.
  Lemma Yisu(p c:word 64)len k:8<=len ->0<k -> (forall a,YD p len a ->YU a 8 c k) ->YU p len c k.
Proof.
unfold YD,YU;intros W K Clear.
destruct(N.le_gt_cases(w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min(w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear(n2w i)ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.
Import QxX QE0 QEf QtM.
Definition Ynj {F}(s:state 64 F)hp tab rows R X p len:=Yisr rows R p len \/YT2 s hp tab 20 24(YtK rows R X)p len.
Lemma YTw {F} X(origin s:state 64 F)hp rows R out tab:Yd6 X origin s hp rows R out ->YgV s hp tab rows R X ->forall p len,Ynj s hp tab rows R X p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros Group(_&Floor&Accounts)p len[J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(Yist X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->YU c k p len).
{ intros c k O;destruct(YLT s hp tab(YtK rows R X) (YAc rows) (YtK rows R X)p len c k Accounts J(or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece).
pose proof(QEf.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn&No&_) &Tk&Kn&_).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.
Lemma Yisv {F} X(origin s:state 64 F)hp rows R out tab bs tx msg fence first owns:Yd6 X origin s hp rows R out ->YgV s hp tab rows R X ->Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X ->Y7 s bs tx msg fence first(Ynj s hp tab rows R X).
Proof.
intros Group Accounts(h&old&fresh&warm&Ptr&A&Lim&BL&TL&MF&Ff&Fh&B&T&O&F0&W&G&ND&_)Cover.
pose proof Group as(_&_&_&_&_&_&H&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(YTw X origin s hp rows R out tab Group Accounts p len J)as(L&K&U&_);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(YTw X origin s hp rows R out tab Group Accounts c k J)as(_&Width&_&Away).
assert(Wide:8<=len).
{ destruct Ready as(_&_&Stride&_).
destruct Part as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
assert(Disjoint:YU p len c k).
{ apply Yisu;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))as(b&n&D&Fit).
specialize(Away b n D);unfold YD in Fit;unfold YU in*;lia. }
unfold YU in*;tauto.
Qed.
Definition YA6(P:word 64->N->Prop) (c:word 64)k:=forall p n,P p n ->YU c k p n.
End QIe.
Module Q8k.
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
Import Parameters.
Import alignment.
Import QN QT QJ QaQ Qau QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqU.
Import Qcj2 Qks Qat.
Import QAW QuW QdO.
  Definition YZh(old X:word 64->N->Prop) (hp top packet:word 64):=forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top/\YU b n packet 96/\ (w2n hp<=w2n b \/exists c k,old c k/\w2n c<=w2n b/\w2n b+n<=w2n c+k).
Import QIe.
Lemma Yisw {F}(origin s:state 64 F)old hp top rows R out packet X(dir:word 64):Yd6 old origin s hp rows R out ->YZh(YA6(Ynj s hp dir rows R old))X hp top packet ->YeLR X top rows(YBW R packet).
Proof.
intros(((Rows&_) &Sep&_) &Below&_)Reserve b n Own.
destruct(Reserve b n Own)as(L&Size&Hi&Packet&Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c&k&Prior&Lo&End)].
- split.
+intros p len[(H&_)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_&_&Bound);lia.
+intros ad r H.
destruct(Rows ad r H)as(_&_& (_&Row&_) &_&_&Bound).
split;[|right;lia].
intros p len Part;right;pose proof(Yjz s hp r p len Row Part);lia.
- split.
+intros p len[(H&Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len(or_introl(or_introl(conj H Ne))));unfold YU in*;lia.
+intros ad r H;split.
*intros p len Part;specialize(Prior p len(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold YU in*;lia.
*specialize(Prior ad 24(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold YU in*;lia.
Qed.
Lemma Yisx {F}(origin s:state 64 F)old hp rows R out packet records zones records0 zones0:Yd6 old origin s hp rows R out ->YlM rows R records0 zones0 -> (forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) -> (forall b len,YNG records zones b len ->YNG records0 zones0 b len \/w2n hp<=w2n b) ->YeAC records zones packet 96 ->YlM rows(YBW R packet)records zones.
Proof.
intros(((Rows&_) &_) &Below&_)Private Ads Zones(Packet&Apart)c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r/\YV r c k) \/ (c=packet/\k=96)).
{ destruct Piece as[[(H&_)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k(or_introl H))as(A&Z).
destruct(Below c k H)as(_&_&End).
split.
+intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k(or_intror H))as(A&Z).
destruct H as(ad&r&Member&Seg).
destruct(Rows ad r Member)as(_&_& (_&Row&_) &_).
pose proof(Yjz s hp r c k Row Seg)as End.
split.
+intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len(ad&i&Key&Zone);exact(Apart ad i b len Key Zone).
Qed.
End Q8k.
Module Qcj4.
Import Qau.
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
Import QmH QBj QxX QlO QsF QPp QE0 QtM Qat QJ Qab.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcj2 Q8k QEf QIe.
Lemma Yisy(s t:S)hp top dir registry R old packet X:YgV s hp dir registry R old ->YZh(YA6(Ynj s hp dir registry R old))X hp top packet ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) -> (forall c k,YT2 s hp dir 20 24(YtK registry R old)c k ->forall a,YD c k a ->memory t a=memory s a) ->YgV t top dir registry(YBW R packet)X.
Proof.
intros(_&Low&A)Reserve New Fit Dom Byte Name Keep.
destruct(YGp _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y4Q _ _ _ _ _ ks ns ord half _))).
refine(Y9j s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia)Dom Byte _ _(fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k(YYj s hp dir _ _ ks ns ord half c k AT Part)a Word).
- apply YeM9;intros p len Own c k Seg.
pose proof(YYj s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys&nodes&order&pos&cap&Layout&Bound&_&_&_&Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private&_)|(-> & ->)]|[Held|Member]].
+exact(YLT _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
+left;lia.
+destruct(Reserve p len Held)as(_&_&_&_& [Fresh|(b&n&Prev&Start&Stop)]).
*left;lia.
*pose proof(Prev c k(or_intror Piece))as Apart.
unfold YU in*;lia.
+exact(YLT _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
End Qcj4.
Module Qcj5.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QfA Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
  End Qcj5.
Module Qcj6.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qev Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QfA Q69 Qag QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import Qcj5.
Import Qt5 Qag Qev Qab.
Local Example history_keeps_directory:keeps_key(strlit "bal_accounts")Yht body=true.
Proof. vm_compute;reflexivity. Qed.
End Qcj6.
Module Qcj7.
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
Import Parameters.
Import alignment.
Import QN QT QJ QaQ QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat.
Import Qa9.
Import ListNotations.
Import SourceSemantics.
Import QbY Qab Qh5 QvP QaX Qef QaT.
Import extra.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qas.
End Qcj7.
Module Qcj8.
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
Import Parameters.
Import alignment.
Import QN QT Qaa QJ QaQ Qau QZ7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqU.
Import Qat.
Import Qa9 Qau.
Import lemmas.
Import ListNotations.
Import QIe QuT Qab QlC QE0 QtM.
Lemma Yisz {F} X(origin last en z finish sys:state 64 F)hp rows R packet tab(h:word 64):Yd6 X origin last hp rows R packet ->YgV last hp tab rows R X ->Yj en=Yj last ->Ycf(Ynj last hp tab rows R X)en z ->Yj sys=Yj finish ->w2n hp<=w2n h -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->Ycf(Ynj last hp tab rows R X)last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(YTw X origin last hp rows R packet tab Group Accounts p len Part)as(_&_&End&_).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold YD in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows&_) &_) &Below&_&Sep&_&Out&_).
destruct(Below packet 96 Out)as(_&_&Bound).
pose proof(Yq packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold YD in W.
destruct Part as[[(L&Ne)|(ad&r&H&Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_&Eq)|Apart];[congruence|unfold YU in Apart;lia].
- destruct(Rows ad r H)as(_&_& (_&_&Clear&_) &Free&_).
destruct Case as[(-> & ->)|Part].
+specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+specialize(Clear packet 96 p len Out Part);unfold YU in Clear;lia.
- pose proof(YLT last hp tab(YtK rows R X) (YAc rows) (YtK rows R X)p len packet 96(proj2(proj2 Accounts))Table(or_introl Out))as Apart.
unfold YU in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End Qcj8.
Module QTJ.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QcD Qbm Qbi Qti QcP QN Qat Qa9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QtP QhN Qau QlC Qaz.
  Definition scan_window(base pos:word 64):table_instance:= {|Yo:=base;Yaw:=8;table_lanes:=1;table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.
Lemma Yit0(P:word 64->N->Prop) (tx:word 64): (forall p n,P p n ->24<=n/\w2n p+n<=w2n tx) -> (exists base n,P base n/\96<=n) ->forall p n a,P p n ->YD p n a ->exists q, (forall c k,YV q c k ->24<=k/\ exists b len,P b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len) /\ exists c k,YV q c k/\YD c k a.
Proof.
intros Bounds(base&size&Buf&Big)p n a Piece W.
destruct(Bounds p n Piece)as(Min&Upper).
set(i:=N.min(w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold YD in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base/\k=88) \/ (c=base/\k=24) \/ (c=base/\k=96) \/ (c=pos/\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists p,n;unfold i in*;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold YD;unfold i in*;lia.
Qed.
Definition Y2U(sys:S)bs(tx arr:word 64) (P:word 64->N->Prop) := (forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\ (exists base n,P base n/\96<=n) /\ (exists w prev,Yay sys w prev/\forall b k c len,YV prev b k ->P c len ->YU b k c len) /\ (forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaU u bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB u hp r) ->forall r,List.In r old ->forall b k c len,YV r b k ->P c len ->YU b k c len).
Theorem Yit1(sys s t:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->Y2U sys bs tx arr P -> (forall q,target_clear sys bs tx arr q ->forall c k,YV q c k ->w2n arr+128<=w2n c ->forall a,YD c k a ->memory t a=memory s a) ->Ycf P s t.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)Keep p n a Piece W.
destruct(Yit0 P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YV q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg(proj1(Limits c k Seg))a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yds;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YU in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YU in*;lia.
Qed.
End QTJ.
Module Qcj9.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Q0C Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTJ Qti Qa9 QaQ.
End Qcj9.
Module QcjA.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Q0C QQL QcP Qwm Qaz QhN QbV Qau Qat QZ Qaa QlC.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTJ Qti QcD Qa9 QaQ.
Import QtP Q4x.
Import finite_map.
  Theorem Yit2(last z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:YaB last hp ix ->w2n arr+128<=w2n(Yo ix) ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->Yh7 z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 -> (forall b k,YV ix b k ->oldOwn b k) ->Yay last ws item ->Yay sys world item -> (forall v q,Yay last v q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k) -> (forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,YV ix c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(Ydw last hp ix c len R Part)as(A&C).
destruct R as(Base&_&Stride&Contents).
pose proof(Yh1 last hp _ _ _ _ Contents Base Stride c len Part)as(_&B&_);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yds;specialize(Span d m Part);lia.
- split.
+exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
*specialize(Cache ws item Start c len b k Part Seg High);unfold YU in*;lia.
*left;specialize(Span c len Part);lia.
+intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yl sys bs i=Yl z bs i).
{ intros i Bound;unfold Yl;apply Write.
- rewrite Yq by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->YaB z h0 q ->Ycf(YV q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(Ydw z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YD in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia. }
pose proof(Yilp z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
*destruct(Y6T z build bs tx h0 previous Rows Ready(Ych z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)as(q&Q&Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
*right;specialize(Span c len Part);lia.
Qed.
End QcjA.
Module QcjB.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Q0C Qwm Qaz Qau Qat Qaa QlC.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTJ QqU Qti QcD Qa9 QaQ.
Import QtP Q4x.
Import finite_map.
Import QcjA Q2N QcF QcC Qb5.
Import panProps.
  Theorem Yit3(last origin z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:Yd6 X origin last hp registry regions packet ->YaB last hp ix -> (forall b k,YV ix b k ->X b k) ->w2n arr+128<=w2n(Yo ix) ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->Yh7 z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 -> (forall b k,YV ix b k ->oldOwn b k) ->Ycf(YV ix)last z ->memaddrs sys=memaddrs last ->be sys=be last ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YGk sys bs ->Yay sys world item -> (forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->YaB sys tx ix/\ target_clear sys bs tx arr ix.
Proof.
intros((_&Sep&_) &_&_&_&_&Region&_)Ready Covered Floor Order Key Before Age Upper Top Packet Inc Kept Dom Byte Name(q&Named&Read&Cache)Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->YaB sys bound ix).
{ intros bound Grow;destruct Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Ygu last sys hp bound _ _ _(table_lanes ix)_ Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len(Covered b len Part))as(_&_&End&Apart&_).
specialize(Apart packet 96 Region).
refine(eq_trans(Write a _ _) (Kept b len a Part Cell));unfold YD in Cell;[lia|].
intros ->;unfold YU in Apart.
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite Yq in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(YrX sys h0 ix(YaQ sys h0 ix(At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(Yit2 sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix(At h0 Age)Floor Order Key Before(N.le_refl _)Upper Top Packet Inc Live Live Cache Write).
Qed.
End QcjB.
Module QcjC.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QaD QcD QF5 Qb5 Qas QB8 QZ QT Qdr Qb3 QbpE QQ Qc9i QJ Q2N QB5 Qlq QN Qat QG Qc5p Qaz QvS Qyq Qtz Qr3 QuJ QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcjB QtP Qc9y QlC QcD QCP Qae.
Theorem Yit4(initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yjp s bs tx buf arr ->YlA s msg ->named_storage_index_covered s X ->96<=bytes ->(forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->Yn z h ->w2n h<=w2n bound ->memaddrs sys=memaddrs s ->be sys=be s ->FLOOKUP(globals sys)(Yag true)=FLOOKUP(globals s)(Yag true) ->YGk sys bs ->Yay sys world item -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\YaB sys bound ix/\target_clear sys bs bound arr ix/\ w2n arr+128<=w2n(Yo ix) /\(forall b k,YV ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(Yhaz s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yaw r=32 ->Yau(YV st)r).
{ intros r I Width;apply YCx;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yhaq initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct(Yhc3 initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)as(top&previous&prior&oldOwn&Top&_&Packet&More& (limit&_&Limit&Grow) &_).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(Yo st)).
{ destruct(proj1 Reg)as(hp&old&fresh&warm&H&Al&Cap&B&Gl&F&Msg&End0&Bs&Ts&Bl&Tr&W&Group&_).
unfold Yn in Ht,H;rewrite Ht in H;injection H as<-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (start&registry' &regions&Group0&_) &_) &_).
unfold Yn in Ht,A;rewrite Ht in A;injection A as<-.
assert(Kept:Ycf(YV st)s z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
pose proof(Yit3 s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X Group0 Live Covered Low OrderB ltac:(lia)RoomB ltac:(lia)Bound Top Packet More Kept Dom Byte(eq_trans Key Name)Cache LiveSys Write)as(Ready&Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End QcjC.
Module Q3k.
Import Q4x QF5 QZv Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QaD QF5 Qb5 Qas QT Qb3 QJ Q2N Q4x QN Qat QvS Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m QqW QqU QtM Qya Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2O Qc9j Qa9 Q4x.
Import Q2B QIe QaD QAW QlC.
  Definition Yit5(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X:=exists ws pl msg,Yd6 X origin last hp registry regions packet/\ YgV last hp dir registry regions X/\ YlM registry regions records zones/\ YhF last ws bs pl msg X item/\ X(n2w 88)(w2n arr+128-88) /\ FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\ Yhb3 sys bs hp/\ (forall top,Yn sys top ->w2n hp<=w2n top) /\ memaddrs sys=memaddrs last/\be sys=be last/\ Ycf(Ynj last hp dir registry regions X)last sys.
Import QTJ Qcj9 QdO Qc9E.
Import QFn QtP.
Definition Yit6(sys:S)bs tx arr(oldX:word 64->N->Prop) :=exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\YaB sys tx ix/\target_clear sys bs tx arr ix/\ w2n arr+128<=w2n(Yo ix) /\(forall b k,YV ix b k ->oldX b k).
Definition Yit7(last sys:S)hp dir packet bs arr buf records zones X:=exists pl rows n bo tx log cell floor stop msg fence first parts,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yj9 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Yc3 last bs tx buf arr msg owns X/\ YcW last hp dir parts records zones/\ Yjp last bs tx buf arr/\Y69 last sys dir/\YOA last sys/\ Yhat last bs/\YlA last msg/\Yhb7 last sys/\ (exists st,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yo st)) /\ Yaw st=60/\Yry last hp parts records zones st) /\ (forall bound,Yn sys bound ->YGk sys bs ->Yit6 sys bs bound arr X).
End Q3k.
Module QcjD.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb5 Qas QeN QT Qb3 QH9 QCP QnJ QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qau Qat QvS QAW QBD Qyq QfA QEj QFn Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO Qlq QAW QBD QvS.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
  Definition Yit8(registry:word 64->table_instance->Prop) (regions:word 64->N->Prop) (b:word 64)n:=forall c k,regions c k \/ (exists ad r,registry ad r/\YV r c k) ->YU b n c k.
Definition Yit9 registry regions:=fun ad=>Yit8 registry regions ad 40.
Definition YitA registry regions:YAR:=fun _ _=>Yit8 registry regions.
  Definition YitB(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX records0 zones0:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,Yjp b bs tx buf arr/\YbF b msg/\YzB b/\ YrP sys b/\named_storage_index_covered b X/\ Yc3 b bs tx buf arr msg owns X/\ Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ (forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\ (forall c k,YNG records zones c k ->YNG records0 zones0 c k \/w2n hp0<=w2n c) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) .
End QcjD.
Module QcjE.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QlO QdO Qat Qau Qa9.
Import QrT QCf Qgw Qad QxT.
Open Scope N_scope.
  Definition YitC(zs:YAR)(area:word 64->N->Prop):YAR:=fun ad k b len=>Yyy(zs ad k)b len/\ Yyy area b len.
Lemma YitD {F}(s:state 64 F)hp dir ps rs zs area:YcW s hp dir ps rs zs ->YhZo s rs area ->YcW s hp dir ps rs(YitC zs area).
Proof.
intros(H&Name&Low&Bounds&Index& [At Rc Cov Sep Pair Fit])Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Head&Buf).
destruct(Reads ad A k)as(r&q&m&c&S& (D&_&C) &_&_&_&_&_&Room&Hd&Data).
rewrite Slot in S;injection S as<-.
destruct W as(D0&Count&C0);rewrite D0 in D;injection D as<-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt Yy)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold YeR;auto|]].
do 6(split;[assumption|]);split.
+exists l,24;split;[split;assumption|lia].
+exists d,(cap*YtM k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A[(p&m&Z&L&U)_].
destruct(Cov ad k p m A Z)as(q&r&Q&B&E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B[(p&m&Z&L&U)_].
specialize(Sep ad peer k p m A B Z);unfold YU in*;lia.
- intros ad peer i j A B Diff b n p k[(q&m&Z&L&U)_] [(r&t&T&E&G)_].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold YU in*;lia.
- intros ad k b n A[(p&m&Z&L&U)_];specialize(Fit ad k p m A Z);lia.
Qed.
End QcjE.
Module QcjF.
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
Import QdO QCz QlO Qat Qa9.
Open Scope N_scope.
Import QsF QxX QE0 QtM QIe Qe9 QlC.
  Lemma YitE {F}(s:state 64 F)hp dir registry R X parts b n:YgV s hp dir registry R X ->YT2 s hp dir 20 24 parts b n ->Ynj s hp dir registry R X b n.
Proof.
intros(_&_&Accounts)(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&Sep&Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply YeM9;intros p len Own c k Seg.
refine(YLT s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.
Theorem YitF {F}(s t:state 64 F)hp top dir registry R X parts records zones:YgV s hp dir registry R X ->YcW s hp dir parts records zones ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Ycf(Ynj s hp dir registry R X)s t ->Yo6 t top dir 20 24 parts(fun _ ad=>records ad).
Proof.
intros Accounts(_&_&_&_&Index&_)Grow D B Keep.
refine(Ye9z s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros b n P a W;exact(Keep b n a(YitE s hp dir registry R X parts b n Accounts P)W).
Qed.
Lemma YitG {F}(s:state 64 F)hp tab parts records zones more others:YcW s hp tab parts records zones ->Yo6 s hp tab 20 24 more(fun _ ad=>others ad) ->YcW s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj(YhaE s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
End QcjF.
Module QcjG.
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
Import QdO QCz QeB QlO Qau Qat Qa9.
Open Scope N_scope.
  Lemma YitH {F}(s x:state 64 F)top hp tab parts records more others:Yo6 s hp tab 20 24 parts(fun _ v=>records v) ->Yo6(set_memory(memory s)x)top tab 20 24 more(fun _ v=>others v) ->Yo6 s hp tab 20 24 parts(fun _ v=>records v/\ others v).
Proof.
intros[E|(Live&ns&nx&Nodes&Next&Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks&ms&ord&half&_&Header&_)|(_&ms&mx&M&X&Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
change(QZ.Yl s tab 64=Word(n2w 1))in One;rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(QZ.Yl s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as<-.
pose proof(proj2 X)as P;change(QZ.Yl s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as<-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.
Import Qla QlT QxT Q4A QBs QxX Qaa Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YitI(x tailfin before b:S)dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:Ydp x dir(Yc0 area tx) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yo6 b hp dir 20 24 parts(fun _ ad=>records ad) ->exists others,Yo6 b hp dir 20 24 parts(fun _ ad=>records ad/\others ad) /\ (forall ad,records ad/\others ad ->area ad 40) /\ YhZo b(fun ad=>records ad/\others ad)area.
Proof.
intros(top&ps&rs&zs&D&Read&_&Lists)Past(_&_&_&Write&_)Frame Low Fit Index.
assert(Keep:forall p n,YeW x top dir ps rs zs p n ->forall a,YD p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(Yon x top dir ps rs zs D p n P)as(L&N&_).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold YD in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(YitH b x top hp dir parts records ps rs Index _).
destruct D as(_&_&_&_&Alt&_).
refine(Ye9z x(set_memory(memory b)x)top top dir 20 24 3 ps ps rs Alt(N.le_refl _)eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros p n P;exact(Keep p n(or_introl P)).
- split;[intros ad[_ A];exact(proj2(Read ad 40(or_intror(or_introl(conj A eq_refl)))))|].
pose proof(YhZp x b top dir ps rs zs _ Lists Keep)as After.
intros ad[_ A]k;refine(YEL b(Yc0 area tx)area _ _ _ _(After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End QcjG.
Module QcjH.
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
Open Scope N_scope.
Import alignment.
Import Qat QeX Qau QfS Qae QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qau Qae.
Open Scope N_scope.
Import Qa9 Qmu QlO QCf.
Import Qlq QcjE QxT QCz QcjF QeX QdO.
  Lemma YitJ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAR ->Prop)more(others:word 64->Prop)area top:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->Yn s top ->Yo6 s top dir 20 24 more(fun _ ad=>others ad) ->YhZo s others area -> (forall ps rs zs,YcW s top dir ps rs zs ->extra top ps rs zs ->next top ps(fun ad=>rs ad/\others ad) (YitC zs area)) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Step.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
set(rs:=fun ad=>records ad/\others ad);set(zs:=YitC zones area).
assert(P:forall b k,YcP parts records zones b k ->YcP parts rs zs b k).
{ intros b k(Cov&Rec&Z);split;[exact Cov|split].
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YU in*;lia. }
assert(Table:forall r,YvK parts records zones r ->YvK parts rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply YitD.
+exact(YitG s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End QcjH.
Module QcjI.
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
Open Scope N_scope.
Import alignment.
Import Qat Qau QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qau.
Open Scope N_scope.
Import Qa9 QlO QCf.
Import Qlq QFn QrT QdO Qb5.
Import QcjG QcjH Qla QlT Q4A QBs Q8k.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YitK(x tailfin before b:S)dir area tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns oldX X hp0:Ydp x dir(Yc0 area tx) -> (forall p len,Yyy area p len ->area p len) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->let bytes:=w2n stop-w2n packet in Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ (forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\ (forall c k,YNG records zones c k ->YNG(fun ad=>area ad 40) (fun _ _=>area)c k \/w2n hp0<=w2n c) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(YitI x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first hp parts records Read Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(YitJ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _ parts _ area hp Scan H Alt Lists _).
intros ps rs zs D(Res&ix&Name&Width&Ready&Protected).
split;[exact Res|split;[intros ad[_ A];left;exact(Ad ad A)|split]].
- intros c k(ad&i& [_ A] &_&Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov&Rec&Z);split;[exact Cov|split].
+intros ad[A _];exact(Rec ad A).
+intros ad j q m[A _] [(r&t&R&L&U)_].
specialize(Z ad j r t A R);unfold YU in*;lia.
Qed.
End QcjI.
Module QcjJ.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb5 Qas QeN QT Qb3 QH9 QCP QnJ QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qau Qat QvS QAW QBD Qyq QfA QEj QFn Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO Qlq QAW QBD QvS.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI Qla QlT Q4A QBs.
Definition YitL(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,Yjp b bs tx buf arr/\YbF b msg/\YzB b/\ YrP sys b/\named_storage_index_covered b X/\ Yc3 b bs tx buf arr msg owns X/\ Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) .
Theorem YitM(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp oldX registry regions:Yin sys(Yc0(Yc0(Yit8 registry regions)tx)) -> (forall area,Yin sys(Yc0 area) ->Ydp x dir area) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->YitL sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->YitB sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX(Yit9 registry regions) (YitA registry regions).
Proof.
intros Seed At Past Pub Frame Low Size(X&P&W&A&O&C&Work&Scan).
exists X;do 6(split;[assumption|]).
refine(YitK x tailfin before b dir(Yit8 registry regions)tx packet stop bs pl rows n bo arr log buf msg fence first cell floor _ oldX X hp(At _ Seed)_ Past Pub Frame Low Size Scan).
intros p len(q&m&Q&L&U)c k K;specialize(Q c k K);unfold YU in*;lia.
Qed.
End QcjJ.
Module QcjK.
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
Import QdO QeB QlO Qau Qat Qa9.
Open Scope N_scope.
Import QE0 QtM.
Import QxT QlT QqU QVC QAW QCf.
  Lemma YitN {F}(origin s:state 64 F)hp tab parts records zones bs X registry R packet(area:word 64->N->Prop):Yd6 X origin s hp registry R packet ->YgV s hp tab registry R X ->YcW s hp tab parts records zones ->YlM registry R records zones ->YBC s bs X -> (forall b len,(forall c k,R c k \/ (exists ad r,registry ad r/\YV r c k) ->YU b len c k) ->area b len) ->YhZq s hp tab parts records zones(Yc0 area hp).
Proof.
intros((_&Sep&_) &_) (_&_&Accounts)Dir Private Ind Clear.
pose proof Dir as(H&_&_&_&_&Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,YNG records zones b len ->Yc0 area hp b len).
{ intros b len Z;split.
- destruct Z as(ad&j&A&J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(Yon s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A& ->)|(ad&j&A&Slot& ->)]].
+refine(YLT s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad&r&V&W)];[now left|right;right;exists ad,r;auto].
+exact(proj1(Private c k K)b A).
+destruct(YeA0 s hp parts records zones ad j b Lists A Slot)as(p&n&Q&L&U).
pose proof(proj2(Private c k K)p n(ex_intro _ ad(ex_intro _ j(conj A Q))))as Away.
unfold YU in*;lia.
- split.
+intros r Name Ready b len B.
destruct(Sep b len(Ind hp r H Ready(or_intror Name)b len B))as(_&_&End&Regions&Rows).
split;[exact End|apply Clear];intros c k[P|(ad&v&V&W)].
*exact(Regions c k P).
*exact(proj1(Rows ad v V)c k W).
+intros ad A k;refine(YEL s(zones ad k)_ ad _ _ _(At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End QcjK.
Module QcjL.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QxX QeB QdO Qau Qaa QZ QCf.
Open Scope N_scope.
Import QlO QcjF Q3k QcjD QIe QlT QlC QtM QAW Qa9 Qat Qab.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YitO(s t:S)hp top tab segments more records zones registry R X b len:YgV s hp tab registry R X ->YcW s hp tab segments records zones ->Ycf(Ynj s hp tab registry R X)s t ->YT2 t top tab 20 24 more b len ->YT2 s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_&_&_&_&Index&_).
destruct(YeDl s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(Head:YT2 s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off Off;unfold Yl;apply(Same tab 88);[exact(YitE s hp tab registry R X segments tab 88 Ac Head)|];unfold YD.
pose proof(Yon s hp tab segments records zones Dir tab 88(or_introl Head))as(_&_&Fit).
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
Qed.
End QcjL.
Module QcjM.
Import Q7m Q2O QciA QM1 Q9B QtP QbV Q0C Qa9 QeN QaR.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qb5 Qas QeN QT QH9 QCP QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QBD QfA Qae Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW QBD.
Import Qcj5.
Import Qt5 Q6g Qbb Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI QlT QBs.
Import QcjJ QHk QcF QcC Q9P.
Lemma YitP(sys before b:S)p bs tx arr oldX msg fence first owns:Yn sys tx ->code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YvY sys sys before bs tx arr ->Yit6 sys bs tx arr oldX ->Y7 b bs tx msg fence first owns ->YrP sys b/\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered) (top&old&fresh&warm&Ptr&_&_&_&F&G&H&I&_).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(YbH _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(YID _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix))).
{ change(FLOOKUP(globals(Yj b))(Yag true)=Some(ValWord(Yo ix))).
rewrite Frame;exact(eq_trans(proj1(YeNf sys before p Code Site))Name). }
assert(Live:YaB b top ix).
{ pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Ygu sys b tx top _ _ _(table_lanes ix)_ Contents ltac:(lia)Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(Ydw sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
split;[exact(Yezb sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite<-(Yba b top hp ix q(YaQ b top ix Live) (YaQ b hp q R)Same);exact Covered.
Qed.
End QcjM.
Module QcjN.
Import Q7m Q2O QciA QM1 Q9B QtP QbV Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb5 Qas QeN QT Qb3 QH9 QnJ QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qat QvS QAW Qyq QfA QEj Qae QFn Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO Qlq QAW QvS.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI QlT QBs.
Import QcjJ QcjM Q9P.
Definition YitQ(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,Yjp b bs tx buf arr/\YbF b msg/\YzB b/\ Yc3 b bs tx buf arr msg owns X/\ Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) .
  Theorem YitR(sys before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:Yn sys tx ->code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YvY sys sys before bs tx arr ->Yit6 sys bs tx arr oldX ->w2n tx<=w2n packet ->YitQ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->YitL sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low(X&P&W&A&Work&Scan).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(YitP sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved(proj1 Scan))as(Origin&Covered).
set(Y:=fun c k=>X c k \/exists h ix,Yn b h/\ FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ YaB b h ix/\YV ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _(conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block&Mark) &Buf&Prefix&Index&Look).
refine(conj(conj(or_introl Block)_)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c&k&J&Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime&top&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&Q&T&U& (Heat&Reserve&Named) &IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k[Part|(h&ix&Ptr&Name&Ready&Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0&Start&_&Base&_&Wide&Live).
unfold Yn in HP,Start,H,Ptr;rewrite HP in Start;injection Start as<-.
rewrite H in Ptr;injection Ptr as<-.
pose proof(Yh1 sys tx _ _ _ _ Live Base Wide c k Part)as(Beg&Size&End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(Ydw b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End QcjN.
Module QcjO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QT QQf QtP QcP QN QVy Qat Qae QdB QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqA Qyq Qlq Qb5 Qc9j QcjM Q3k.
  Lemma YitS(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->88<=w2n bs ->account_snapshot sys b bs tx ->Yb7 b tx ->target_clear sys bs tx arr ix ->w2n arr+128<=w2n(Yo ix) ->Yau(fun p len=>p=buf/\len=64)ix -> (forall h q,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo q)) ->YaB b h q ->q=ix) ->Yjp b bs tx buf arr.
Proof.
intros(_&top&os&rs&zs&old0&fresh0&index&Ptr&_&Rows&_&_&Strong&_)Small Snap Fields(Span&_&_&Block)Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k[(-> & ->)|[(-> & ->)|(r&I&Part)]]Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+assert(Old:forall r,List.In r old0 ->YaB b top r)by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(Yif b hp top bs _ _ _ Bl Rows(fun a A=>Ready a(in_or_app _ _ _(or_introl A))) (fun a A=>YaQ b top a(Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+destruct(YhSA _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Fields spec(Yo r)Member Slot).
pose proof(YtX b hp r p len(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End QcjO.
Module QcjP.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QdO Qau QCf.
Open Scope N_scope.
Import QlO Q3k QcjD QlT QAW Qa9 Qat Qab.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcjL.
Definition YitT ix(b:word 64)len:=forall c k,YV ix c k ->YU b len c k.
  End QcjP.
Module QcjQ.
Import Q7m Q2O QciA QM1 Q9B QtP Qaa Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qb5 Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qau Qat QAW QfA QEj Qae Q69 Qag QZ QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI Qla QlT Q4A QBs.
Import QcF QcC QcG QcjP Qag QEj.
  Theorem YitU(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first owns area:code sys=Yi ->reached body sys p before ->reached body sys site x ->YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ydp x dir(Yc0 area tx) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->forall hp ac,Yn b hp ->FLOOKUP(globals b)(Yag false)=Some(ValWord(Yo ac)) ->YaB b hp ac ->forall c k,YV ac c k ->area c k.
Proof.
intros C At Visit(_&h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&N&_&_&R&_) (top&ps&rs&zs& (Ptr&_) &_&Read&_)Past(_&_&_&Write&_)Frame Low Fit hp ac HP Name Ready.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct system_account_index_name as(Closed&Check).
assert(Key:FLOOKUP(globals b)(Yag false)=FLOOKUP(globals x)(Yag false)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(Yaf _ _ Closed _ _ _ _ C Check At)) (eq_sym(proj2(Yaf _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->Yl b(Yo index)i=Yl x(Yo index)i).
{ intros i Bound;unfold Yl.
assert(Seg:YV index(Yo index)88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(Yo index))in Base.
rewrite(f_equal(fun z=>memory z((Yo index+n2w i)%w))Frame:memory b((Yo index+n2w i)%w)=memory before((Yo index+n2w i)%w)).
rewrite Write.
- apply(Past(Yo index)88 _ ltac:(lia)ltac:(lia)End).
unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:YEc b(Yo index)=index).
{ rewrite<-(YrX x h index(YaQ x h index R))at 2.
unfold YEc,YQU;now rewrite !Word by lia. }
rewrite Same,(YrX b hp ac(YaQ b hp ac Ready))in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End QcjQ.
Module QcjR.
Import Q7m Q2O QciA QM1 Q9B QtP QcP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb5 Qas QeN QT Qb3 QH9 QnJ QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qat QvS QAW QfA Qae QdB QFn Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO Qlq QAW QvS.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI Qla QlT Q4A QBs.
Import QcjJ QcjM Q9P.
Import QcjN QcjO QcjP QcjQ QcG QcF QcC.
Definition YitV(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,YbF b msg/\ Yc3 b bs tx buf arr msg owns X/\ Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) .
Theorem YitW(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yn sys tx ->code sys=Yi ->reached body sys p before ->reached body sys site x ->Yj b=Yj before ->YvY sys sys before bs tx arr ->Yit6 sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb7 b tx -> (forall area,Yin sys(Yc0 area) ->Ydp x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys tx ix ->Yau(fun c len=>c=buf/\len=64)ix/\ Yin sys(Yc0(Yc0(YitT ix)tx))) ->YitV b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->YitL sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(X&Warm&Work&Scan).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
refine(YitR sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX HP C At Frame Through Saved Low _).
pose proof(proj1(YitP sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved(proj1 Scan)))as Origin.
destruct Saved as(ix&Name&Size&R&Clear&Floor&_).
destruct(Index ix Name R)as(Buf&Seed).
assert(Unique:forall h q,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo q)) ->YaB b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top&_&N&I).
rewrite Name in N;injection N as Same.
exact(Yba sys top tx q ix(YaQ sys top q I) (YaQ sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _(conj Warm(conj _(conj Work Scan)))).
- exact(YitS sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(YitU sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ext(YitT ix)C At Visit Reg(Reads _ Seed)Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End QcjR.
Module QcjS.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QfA Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI QlT QBs.
Import QcjP QcjQ QcjM Qc9j Q4x.
  End QcjS.
Module QcjT.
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
Import Qat Qau QfS QaT Qa9 QT QJ QZ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qau.
Open Scope N_scope.
Import QlO QCf Qatu QxX QgU QdQ QCz Qha Qat QcjP Qa9 Qkk.
Lemma YitX {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)ix: (forall p n,YT2 s hp tab size stride parts p n ->YitT ix p n) ->Yo6 s hp tab size stride parts(fun _ p=>records p) ->Yo6 s hp tab size stride(fun c k=>parts c k \/YV ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Yxb parts tab stride ks ns ord cap ->Yxb(fun c k=>parts c k \/YV ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,Yr5 tab ks ns ord cap stride p m ->YU q n p m).
{ intros p m Piece;destruct(Ceiling p m(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece))))))))))q n Part);[now right|now left]. }
unfold YoY;repeat split;apply Flip;unfold Yr5;auto 8. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
Lemma YitY {F}(s:state 64 F)hp tab parts records zones ix:YcW s hp tab parts records zones ->YaB s hp ix -> (forall p n,YT2 s hp tab 20 24 parts p n ->YitT ix p n) ->YcW s hp tab(fun c k=>parts c k \/YV ix c k)records zones.
Proof.
intros(H&Name&Base&Bounds&Index&Lists) (Lo&_&Wide&Live)Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n[Q|Part];[exact(Bounds q n Q)|].
exact(Yh1 s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(YitX s hp tab 20 24 parts records ix Reads Index)|].
refine(Ye96 s s hp hp parts _ records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
+intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+intros q n x Q Cell;reflexivity.
Qed.
End QcjT.
Module QcjU.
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
Open Scope N_scope.
Import alignment.
Import Qat QeX Qau QfS Qae QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qau Qae.
Open Scope N_scope.
Import Qa9 Qmu QlO QCf.
Import Qlq QcjE QxT QCz QcjF QeX QFn QdO.
Import QcjP QcjT QxX.
Lemma YitZ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64 ->Prop)more(others:word 64->Prop)top ix:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->Yn s top ->Yo6 s top dir 20 24 more(fun _ ad=>others ad) ->YhZo s others(YitT ix) -> (forall ad,others ad ->YitT ix ad 40) -> (forall ps c k,YT2 s top dir 20 24 ps c k ->YitT ix c k) ->YaB s top ix ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\Yry s hp parts records zones ix).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Ad Pieces At.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
set(area:=YitT ix);set(extended:=fun p k=>parts p k \/YV ix p k).
set(rs:=fun ad=>records ad/\others ad);set(zs:=YitC zones area).
assert(P:forall b k,YcP parts records zones b k ->YcP extended rs zs b k).
{ intros b k(Cov&Rec&Z);split;[|split].
- destruct Cov as(p&n0&Q&Low0&High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YU in*;lia. }
assert(Table:forall r,YvK parts records zones r ->YvK extended rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(YitY s top dir parts rs zs ix _ At(Pieces parts));apply YitD.
+exact(YitG s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad[_ A];exact(Ad ad A c len Seg).
- intros ad j p k _[_(q&m&Q&L&U)].
specialize(Q c len Seg);unfold YU in*;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End QcjU.
Module QcjV.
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
Open Scope N_scope.
Import alignment.
Import Qat Qau QfS Qae QaT Qa9 QT QJ QaQ QeB QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qaa QiN Qab QJ Qau Qae.
Open Scope N_scope.
Import Qa9 QlO QCf.
Import Qlq QFn QdO.
Import QcjG Qla QlT Q4A QBs Q8k.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcjP QcjU QlO QeB.
Theorem Yita(x tailfin before b:S)dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns(extra:word 64->Prop):Ydp x dir(Yc0(YitT ix)tx) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop -> (forall h,Yn b h ->YaB b h ix) ->let bytes:=w2n stop-w2n packet in Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\Yry b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(YitI x tailfin before b dir(YitT ix)tx packet stop bs pl rows n bo arr log buf msg fence first hp parts records Area Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(YitZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra parts _ hp ix Scan H Alt Lists Ad _(Ready hp H)).
intros more c k Piece.
destruct Area as(top&ps&rs&zs&D&Read&_).
destruct Pub as(_&_&_&Write&_).
assert(Keep:forall p n,YeW x top dir ps rs zs p n ->forall a,YD p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(Yon x top dir ps rs zs D p width P)as(L&N&_).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold YD in W;rewrite Yq in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k(YxF x b top hp dir ps more rs zs D Keep c k(or_introl Piece)))).
Qed.
End QcjV.
Module QcjW.
Import Q7m Q2O QciA QM1 Qe9 Q9B QtP QbV Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaD Qb5 Qas QeN QT Qb3 QH9 QnJ QJ Qab QpH QqH QPv QBj QGa QQj QBs Qlq QN Qau Qat QvS QAW QfA Qae Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO Qlq QAW QvS.
Import Qcj5.
Import Qt5 Q6g Qbb Qab.
Import Qcj6 Q3k QTJ Q2B QtP.
Import QcjD QcjI Qla QlT Q4A QBs.
Import QcjJ QcjM Q9P.
Import QcjN QcjO QcjP QcjQ QcG.
Import QcjR QcjV QcY5 QBj QGq QVl Qe9 Qb8N QHk.
Definition Yitb(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbF b msg/\ YbK b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\ exists X,Yc3 b bs tx buf arr msg owns X/\ forall top,Yn b top ->YZh oldX X hp0 top packet.
Theorem Yitc(sys x tailfin before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YvY sys sys before bs tx arr ->Yit6 sys bs tx arr oldX ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV before dir tx -> (forall area,Yin sys(Yc0 area) ->Ydp x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys tx ix ->Yau(fun c len=>c=buf/\len=64)ix/\ Yin sys(Yc0(Yc0(YitT ix)tx))) ->Yitb b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->YitV b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered)Room Fit Past Pub Limits Steps Seed(Warm& (Tables&Packet) &X&Work&Reserve).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top&_&_&_&Ptr&_&_&_&Tx&Fm&After&Bound&_).
destruct(Yiba before b dir tx Frame Limits)as(Reads&h&ps&rs&zs&D&End).
pose proof(YhaH b bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)Packet Reads ltac:(lia))as Together.
assert(Gap:YSX b dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold YU in*;lia. }
destruct(YezU b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables(or_intror(conj eq_refl eq_refl))ltac:(lia) (YibZ b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap) (proj1 Warm)(proj2 Warm))as(Rt&hp&parts&records&zones&old&fresh&index&H&B&C&T&E&F1&G&I&J&K&L&M&N1&O&Q&U&V&Heat&IX).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix))).
{ change(FLOOKUP(globals(Yj b))(Yag true)=Some(ValWord(Yo ix))).
rewrite Frame;exact(eq_trans(proj1(YeNf sys before p Code Site))Name). }
assert(Live:forall u,Yn b u ->YaB b u ix).
{ intros u Eq;unfold Yn in Eq;rewrite Ptr in Eq;injection Eq as<-.
pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Ygu sys b tx top _ _ _(table_lanes ix)_ Contents ltac:(lia)Width eq_refl(eq_trans(f_equal(fun z=>memaddrs z)Frame)(YbH _ _ _ _ Site)) (eq_trans(f_equal(fun z=>be z)Frame)(YID _ _ _ _ Site))_)))).
intros c len a Part Cell;pose proof(proj1(Ydw sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
assert(Scan:Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun u _ _ _=>YZh oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(Yita x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns(fun u=>YZh oldX X hp0 u packet) (Steps _(proj2(Seed ix Name Ready)))Past Pub Frame ltac:(lia)Fit Live Scan)as(_&u&parts' &records' &zones' &old' &fresh' &index' &H' &B' &C' &T' &E' &F1' &G' &I' &J' &K' &L' &M' &N1' &O' &Q' &U' &V' & (Heat' &Res&Cat) &IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End QcjW.
Module QcjX.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qti QN Qat Qa9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QtP QhN Qau Qaz.
Import QTJ QIe Q5S QaR.
Lemma Yitd(sys:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->Y2U sys bs tx arr P ->forall p n a,P p n ->YD p n a ->exists q c k,target_clear sys bs tx arr q/\YV q c k/\YD c k a.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)p n a Piece W.
destruct(Yit0 P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YV q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _(conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Yds;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YU in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YU in*;lia.
Qed.
Theorem Yite(sys s:S)bs tx arr P msg fence first owns:w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->Y2U sys bs tx arr P ->Y7 s bs tx msg fence first(Yyo sys bs tx arr owns) ->Y7 s bs tx msg fence first P.
Proof.
intros Low Key Clear(hp&old&fresh&warm&Ptr&A&Cap&Bl&Tx&Fm&After&Bound&B&T&O&F&W&Group&Nd&_).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_&_&Stride&_).
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
apply Yisu;[lia|exact Positive|].
intros a Cell.
destruct(Yitd sys bs tx arr P Low Key Clear p n a Part Cell)as(q&d&m&Good&Piece&Inside).
specialize(Sep d m c k(or_intror(ex_intro _ q(conj Good Piece)))Seg).
unfold YD in Inside;unfold YU in*;lia.
Qed.
End QcjX.
Module QcjY.
Import Q7m Q2O QciA QM1 Q9B QtP QJG Q0C Qa9 QeN QaR.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs Qn9 QN Qau Qat QAW QfA Qae Q69 QZ QaT Qbm QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import QIe Qcj5.
Import Qt5 Qab.
Import QcjX QaJ QbZ QqA QMF QcF QVC.
  Definition available(P:word 64->N->Prop) (packet hp:word 64) (b:word 64)n:=88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YU b n packet 96/\YA6 P b n.
Theorem Yitf(s:S)bs tx msg fence first owns P(packet hp:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yn s hp -> (forall r,List.In r[bs;tx;msg] ->forall n,(r=bs/\n=80) \/ (r=tx/\n=72) \/ (r=msg/\n=176) ->available P packet hp r n) ->Yj7 s bs tx msg owns(available P packet hp) /\ (forall top r,Yn s top ->Ybl s top r ->Yl s tx 40=Word(Yo r) \/Yl s bs 72=Word(Yo r) ->forall c k,YV r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(Yi6 s bs tx msg fence first owns P R Q)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,YV r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live&Apart).
destruct(YKA s hp r c k Live Part)as(A&W&E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(Yo r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k(or_introl Packet)Part);unfold YU in*;lia.
- intros p n Z;destruct(Apart p n c k(or_intror Z)Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(Yif s top hp bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yif s top hp tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yif s top hp msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r&c&k&J&Seg&C)]]].
+exists bs,80;exact(conj(Cells bs ltac:(cbn;auto)80 ltac:(auto))C).
+exists tx,72;exact(conj(Cells tx ltac:(cbn;auto)72 ltac:(auto))C).
+exists msg,176;exact(conj(Cells msg ltac:(cbn;auto)176 ltac:(auto))C).
+exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready[Tx|Block].
+destruct(YA2 _ _ _ Tr(Build_record_table 40 52 56 8)ltac:(cbn;auto 8))as(q&I& (_&Slot) &_).
change(Yl s tx 40=Word(Yo q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(Yba s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
+destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Slot) &_).
change(Yl s bs 72=Word(Yo q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(Yba s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End QcjY.
Module QcjZ.
Import Q7m Q2O QciA QM1 Q9B QtP Qaz Q0C Qa9 QeN QaR.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qb5 Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qau Qat Qaz QvS QAW QfA Qae Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW QvS.
Import QIe Qcj5.
Import Qt5 Qab.
Import QcjX QcC QVC.
Import QcjY.
Theorem Yitg(s:S)bs tx msg fence first owns P(packet hp buf arr old:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yn s hp ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->88<=w2n buf ->w2n buf+64<=w2n tx ->YA6 P buf 64 -> (forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) -> (forall top r,Yn s top ->YaB s top r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->available P packet hp b len) ->Yc3 s bs tx buf arr msg owns(available P packet hp) /\ forall top,Yn s top ->YZh(YA6 P) (available P packet hp)old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h&_&_&_&H&_&_&Bt&Tf&Fm&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y&os&fs&ws&Y&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Y;rewrite Ptr in Y;injection Y as<-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall(b:word 64)n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->available P packet hp b n).
{ intros b n L W E;unfold available,YU;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(A&_);left;lia. }
assert(Suffix:forall(b:word 64)n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->available P packet hp b n).
{ intros b n L W E;unfold available,YU;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(_&_&A);right;lia. }
destruct(Yitf s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr ltac:(intros b _ n[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))as(Look&Tables).
split.
- unfold Yc3;split.
+split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready(or_introl Hit))].
+split;[unfold available,YU;repeat split;try lia;try(left;lia);exact Keep|].
split;[apply Prefix;change(w2n(n2w 88:word 64))with 88;lia|].
split;[|exact Look].
intros top r Ht Ready[Hit|Name].
*exact(Tables top r Ht(YaQ s top r Ready) (or_intror Hit)).
*exact(Named top r Ht Ready Name).
- intros top T;unfold Yn in T;rewrite Ptr in T;injection T as<-.
intros b n(L&W&E&Sep&Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End QcjZ.
Module Qcja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD Qas Qb3 Qbq9 Qab QBj QcY5 QaR Qat QLj.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcjX Q5S QTJ QBs QbZ QcG Qaz.
Lemma Yith(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first(Yyo sys bs tx arr owns)packet(w2n stop-w2n packet) ->Ycb x tailfin bs tx msg fence first ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->Y2U sys bs tx arr P ->Y7 b bs tx msg fence first owns/\ Y7 b bs tx msg fence first P.
Proof.
intros owns(R&_)Pass(Tables&Db&Bb&Keep&Keys)Frame Msg Len Low Key Clear.
pose proof Tables as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=Yyo sys bs tx arr owns).
pose proof(Yh31 tailfin before bs tx msg fence first ext packet(w2n stop-w2n packet) (Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(Ywg before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(Yite sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h&old&fresh&warm&Ptr&A&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W& (Group&Apart) &Nd&Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live&Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End Qcja.
Module Qcjb.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QfA Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k Q2B.
Import QcjD QcjI QlT QBs.
Import QcjJ QcjM.
Import QcjN QcjO QcjP QcG.
Import QcjR QcjV QcY5 QBj.
Import QcjY QcjZ QcjX QcjW Qcja QcjL QtP QTJ Q6T QcjQ Qa9 Q5S.
End Qcjb.
Module Qcjc.
Import Q7m Q2O QciA QM1 Q9B QtP Q0C Qa9 QeN.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import Qas QeN QT QH9 QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QAW QfA Q69 QaT QDm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciB Qcj4 Q8k QdO QAW.
Import Qcj5.
Import Qt5 Qab.
Import Qcj6 Q3k Q2B.
Import QcjD QcjI QlT QBs.
Import QcjJ QcjM.
Import QcjN QcjO QcjP QcG.
Import QcjR QcjV QcY5 QBj.
Import QcjY QcjZ QcjX QcjW Qcja QcjL QtP QTJ Q6T QcjQ Qa9 Q5S.
Import QmO QpH Q0C.
  End Qcjc.
Module Qcjd.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T Qla QlT QdB QaT QciE Q4A QaP Q5S QgQ Qbp QtP Qat Qcfd Qcfc QcfT QcP QBs QeN Qti Qc9j Q2N.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb5 Qas QT Qa3 QbF QaH QJ Qab QM1 Q9P QcJ Qi4 QcG QfF QN Qat Qa2 Qt5 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QcjD QTJ Q3k QpH.
Import QcjL QcjR QcjS Qc9j.
Import QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiti(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yn sys tx ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p before ->reached(Yh guestFn_process_unchecked_system_transaction)sys site x ->Yj b=Yj before ->YvY sys sys before bs tx arr ->Yit6 sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YLn x tailfin tx ->Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb7 b tx -> (forall area,Yin sys(Yc0 area) ->Ydp x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys tx ix ->Yau(fun c len=>c=buf/\len=64)ix/\ Yin sys(Yc0(Yc0(YitT ix)tx))) ->YnV before dir tx ->w2n msg+176<=w2n packet ->Yitb b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->YitL sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(YitW sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(Yitc sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.
Import Qcjb Qcjc Qcja.
End Qcjd.
Module Qcje.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qas QZ QU Qdv Qb3 Qmv QQ Qel QbB QvP Qac QJ QkY QN QG Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR.
Import alignment.
Import HostMemory.
Import QZR QeF QyK QsP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QaR Qb3 Qel Qas Qt5 Qk3 QaQ Qby QJ QZ Qh5 QaH QaU QQ Qac QkS Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 QavW QcbJ QBI Qxd QSj.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) -> (forall p z,reached Ycq en p z ->YbC z log) ->wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Yow en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->process_cache_exit start mid bs arr tx msg fence first packet.
Definition creation_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yd9 route msg packet ->reached QG.entry_call start Yd9 route ->evaluate(Yd9,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) -> (forall key,List.In key Yr3 ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybk entry Yd9 route ->registered route ->Yow route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet ->YdM start last bs arr.
Definition wrapper_cache_children site ls ret val:=Yir0 start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yow site bs pl rows n bo arr tx log buf msg fence first ->YdM start entry bs arr -> (sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\ (ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).
Theorem wrapper_children_cache site ls ret val:mapped start ->wrapper_cache_children site ls ret val ->Yir1 start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process&Create).
destruct Layout as(Named&Region&Cell&Low&_&_&_&_&Cat).
assert(Visit:reached QG.entry_call start Ybk s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YzA s ret val(proj1 Ms)Run)as(packet& -> &Hp&_).
assert(Origin:forall p en,reached Ybk s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(Yihx s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Heap&Keys&Globals&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cache Tables(fun b len Own=>or_introl(or_introl Own))Heap Span(Globals(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
destruct Low as[->|Low].
- apply(YihX start last ret bs arr Frame).
exact(Create eq_refl route last packet stop(Origin _ _ To)AtRoute End ltac:(lia)Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(YeDy route last packet msg(proj1 Mr)Out Msg(YczF route last msg ptr _ Msg Target Low End)End)as(en&mid&frame&post&Inside&Body&EnFrame&Message&ResultAt&Post&Bind&Result).
pose proof(YaP _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet(path_mapped _ _ _ _ Mr ResultAt)Post Bind Result Frame Room _).
assert(Names:forall p z,reached Ycq en p z ->YbC z log).
{ intros p z R.
exact(Yl8 Ybk s _ z log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(Yj en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _(or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names(Origin _ _(reached_trans _ _ _ _ _ _ To Inside)) (reached_trans _ _ _ _ _ _ AtRoute Inside)Body ltac:(lia)Message Room Span(allocation_heap_frame s route en packet stop Heap EnFrame)_(YgR route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init) (creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache) (process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(Yj en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End Qcje.
Module Qcjf.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv Qvo QaE QBA Qx2 QaL Qb50 QaJ Qat QaT QbE Qa0 QxM.
Open Scope N_scope.
Import QOU Qyg Qpa QcU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q1K Qml QeK Qas QZ Qdv QaE QOU QLN Qau Qat Qaz QxM.
Open Scope N_scope.
Import QsP.
Theorem Yitj(s:S)bs pl rows count bo arr tx log builder msg fence first:Yak s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbC s log ->(storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1)) ->YAU s tx log ->exists address,YbN s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound(Journal&Cap) ((address&_& (_&Addr) &EmptyRoot&Low&_) &Next) (History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybv s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yo outer))in Slot.
assert(address=Yo outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:YaT s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+YP<=w2n(Yo outer))by lia.
assert(Terminal:Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF[])).
{ pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _(proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:YnR s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yl s(YhU log i)0=Word(Yo outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yiaw s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yo outer),[];split;[|apply Yerx].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _)))))); [lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
  Lemma Yitk(s:S)bs pl rows n bo arr tx log buf msg fence first:sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YP<=w2n tx ->YbC s log -> (storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1)) ->YAU s tx log ->Yow s bs pl rows n bo arr tx log buf msg fence first ->Yrb s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YeA s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(Yitj s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:YfZO ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
  exists ws,(YE bs),(fun _ _=>False);split.
- exact(YeA s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YRo s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YU in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End Qcjf.
Module Qcjg.
Import Qbf Qdb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QnC QJ SiteTracker Qe0 Qav QF4 Qb1Z QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ5 QbLt QbJ9 Qf5 Qa4 QnT Qaj.
Definition Yitl(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "auths") |_=>false end.
Local Example outside_auth_start:forallb(YaD Yitl Yfi6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter Yitl YmL(preserves_key journal_key 10)YcL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yitm {F}(en gate:state 64 F):mapped en ->reached YcL en YkE gate ->FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:Yitl YkE=true)by reflexivity.
pose proof(Yfi7 Yitl en gate _ outside_auth_start(proj1 M)R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq E;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(Yfqi Yitl YmL(preserves_key journal_key 10)YcL en P Same _ _ _ checked_auth_prefix en YkE gate(lr0 _ _)eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mx.
exact(Same x z(YdJ no_reads Yh3 q Pure x z o(proj1 Mx)E)Live).
- intros q f xs Off Write Here x body ls rt o z Path Live(vs&Args&Look&Tick)E Good.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mx.
rewrite(proj1 Mx)in Look.
exact(eq_trans(YbM journal_key 10 f Write vs body ls rt Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)Live).
Qed.
End Qcjg.
Module Qcjh.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab Qac QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi Ql4 QbIj QyN QbX QlD.
Import asm.
Import panLang.
Import Q4I QbIh Qap.
Import extra.
Import QQs QbJ4 Qmv QbJ6 QEs QbJ8 QbJ9 Qbo QaU.
Local Opaque evaluate Yi.
Import QXd Qcjg QnT.
Local Opaque Yg9.
Theorem Yitn {F}(s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->Ytl s msg bs ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists written second stop head last te ben auths count r,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YCT head YnM written 20 24 second/\Yzs head second stop 20 24/\scan head/\YU7 s head written/\ FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key/\ reached YcL s Yg9 head/\evaluate(Yg9,head)=(r,last) /\YaX r/\clock t<=clock last/\Yj t=Yj last/\ Yl s msg 8=Word te/\Yl s msg 0=Word ben/\Yl head te 144=Word auths/\Yl head te 152=Word count/\ Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\ Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\ Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(YfiI YcL s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
pose proof(Yitm s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(Yfi0 _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached YcL s Yg9 head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Yg9,head))as[r z]eqn:E.
assert(Exit:YaX r/\Yj t=Yj z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YKx _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YKx _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yz2 gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End Qcjh.
Module QSR.
Import Qcjf.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE QaJ Qat QaT QxM.
Open Scope N_scope.
Import QOU QcdH QzU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yito(s:S)bs arr tx log:YAU s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_&rn&Name&_&Targets)world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name)N)as Same;injection Same as<-.
destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite Slot in Cell;injection Cell as<-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.
Definition YqH(s:S)tx fence:=storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1).
Theorem Yitp(s:S)bs pl rows count bo arr tx log builder msg fence first:Yak s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbC s log ->YqH s tx fence ->YAU s tx log ->exists address,Yks s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(Yitj s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)as(address&prior& (rn&State) &Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End QSR.
Module Q5T.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdr Qat QaT QbE Qa0 QxM.
Open Scope N_scope.
Import QOU QcdH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QSR QJS Qby Qa9 Qaa.
Import lemmas.
Lemma Yitq(s:S)bs tx fence:Yej7 s bs tx fence ->storage_before s tx fence ->YqH s tx fence.
Proof.
intros(old&fresh&_&Tr&Ready)Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr&_& (_&Field) &Empty&_).
rewrite Slot in Field;injection Field as<-.
destruct(Ybv s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq& (_&Cell) &_).
change(Yl s tx 32=Word(Yo outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(Yiav s fence outer R Empty)as Zero.
destruct R as(_&_&_&_&_&_&_&_& [(Lay&Head&_)|(pos&next& ((Lay&_) &_) &Range&Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_&_&_&_&_&_&_&_&_& (_&Count) &_).
rewrite(proj2 Zero)in Count;injection Count as<-;change(w2n next=2*0)in Twice;lia.
Qed.
Lemma Yitr(s en after:S)bs tx fence packet stop h:Yej7 s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->table_heap_frame s en packet stop ->table_heap_frame en after h h ->YqH after tx fence.
Proof.
intros Cold Storage Below[P Q _[Grow _]_ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as<-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(YFx s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(Yitq s bs tx fence Cold Storage))as Next.
destruct Storage as(addr&_& (_&Field) &_&Floor&Bound).
intros tab Slot;unfold Yl in*.
rewrite Keep in Slot by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as<-.
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.
  Definition Yits(s t:S)tx:=forall tab,Yl s tx 32=Word tab ->Yl t tx 32=Word tab/\Yl t tab 56=Yl s tab 56/\ Yl t tab 64=Yl s tab 64.
Lemma Yitt(s t:S)tx fence:YqH s tx fence ->Yits s t tx ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->YqH t tx fence.
Proof.
intros((tab&_& (Dom&Field) &Root&Bounds) &Next)Frame D T.
destruct(Frame tab Field)as(Link&Rt&Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold YeB;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as<-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Q5T.
Module QY1.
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
Import QZ QRw Qaa QaE Qx2 QnT QR8 QN Qau Qat QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR QAq QZM.
Import Qb0v Qb90 QaL QbE QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->YqH e tx fence ->YeV tx log site/\YqH site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(Yne e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(Yitt e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(Yf2E e site bs tx msg fence first hp top owns fence(w2n first-w2n fence)Group H Last Grow(N.le_refl _) (or_introl Owned)Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhU log i)off=Yl e(YhU log i)off).
{ intros i off Lt Fit.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeY4 e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YCN e hp r b len T Seg)as(L&_&Upper).
destruct(YY2 off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybv e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yan e tx(record_offset spec)(Yo r))by(split;[exact Dom|now rewrite Off]).
pose proof(Yebt e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)fence(w2n first-w2n fence)b len Owned Seg)as Away.
unfold YD in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QY1.
Module Qcji.
Import lemmas.
Import QGS QY1 QOt QSR QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qaa Qap QaG QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeV tx log s/\YqH s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_journal Ya4).
{ refine(Yhhg en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Qcji.
Module Qcjj.
Import QaE QXH Qcji QY1 QnT QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QGS Qcb9 Qcb3 QRj QAm QaU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Qcjj.
Module Qcjk.
Import Qcji QY1 QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGS Qcb9 Qcb3 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _ Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Qcjk.
Module Qcjl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QhA Qau Qat Qa0 QZ Qa9 Qaa QaT QU QbE QaQ.
Import lemmas.
Import pan_commonProps.
Import Qb3o Qb4Z Qb4Y.
Import HostMemory.
Import QcbA QSR.
Theorem Yitu(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>record_offset row<>32|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YqH s tx fence ->Yl t tx 32=Yl s tx 32 ->YqH t tx fence.
Proof.
intros R Member Different Slot M T K V Run((tab&TxName& (Dom&Field) &Root&Below&End) &Next)Preserve.
split.
- refine(Yihj s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as<-.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(Yihi s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yl s tx 32=Word(Yo q))in Sl;rewrite Field in Sl;injection Sl as ->.
unfold Yl.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qcjl.
Module Qcjm.
Import QT.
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
Import QZ QRw Qaa QaE Qx2 QnT QOU QN Qau Qat QaT Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qby QaR.
Import Qb90 QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcbA Qcjl QsA QbOE QQ QU QaQ.
Theorem Yitv(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns tx 72 ->owns log YP ->YAU s tx log ->YqH s tx fence ->YAU t tx log/\YqH t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp&_&fresh&_&H&Al&Max&BT&TF&FM&MF&FH&_&_&_&Tr&_&_&_&Bounds).
destruct(YqA s t hp ret M H Al Max Run)as(_& (top&Last&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(Yihl s t bs tx msg fence first owns in_block row dst key value ret Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72 _ Tx).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(Yitu s t bs tx msg fence first owns in_block row dst key value ret Group Member _ Slot M T K V Run St(Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))by(rewrite(YfxA s t _(proj1 M)Run _(or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_&_&Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt Fit.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply(Keep log YP _ Log).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeY4 s t tx log hp n top n H Count(N.le_refl _)Old Last(proj1 Grow)Next D B _ Cells _).
*intros off r I Field Ready b len x Seg In.
destruct(YY2 off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(Yihi s t bs tx msg fence first owns in_block row dst key value ret spec j r hp Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready)M T K V Run b len x Seg In).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&prevKey&val&Cell&K0&V0&off&I&Dom&Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcjm.
Module Qcjn.
Import Qbh QT.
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
Import QZ QaE QN Qau Qat QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR.
Import QbE QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcbA QsA QQ QU QaQ.
Import Qb9P Qcjm Qb9N QcH Qs2 Qb8x QeR QcSS QazI Qa9 Qbm.
Definition Yitw(s:S)(side:option bool)row dst key(owns:word 64->N->Prop):=match side with|None=>True|Some block=> (block=true ->row=YaL) /\ (Yf2P s dst key \/ (w2n key+record_key_size row<=dimword 64/\ (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a)))end.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitw s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeV tx log s ->YqH s tx fence ->YeV tx log t/\YqH t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log(Links&J)St.
destruct(Yitv s t bs tx msg fence first owns log in_block row dst key value ret Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt&Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only&Q).
destruct block;[exact(Yf2W s t bs tx msg fence first owns true row dst key value ret Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|exact(Yf2W s t bs tx msg fence first owns false row dst key value ret Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(Yihl s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Ybv s msg _ _ row Warm Member)as(pre&r&post&WarmEq& ((_&Dptr) &_)).
cbn[YM9]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YD in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Ylk s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell). }
destruct(YqA s t hp ret M H A Max Run)as(Names& (top&Pt&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiMz s t bs tx msg fence first hp top old fresh warm owns L Cold Pt(proj1 Grow)_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End Qcjn.
Module Qcjo.
Import alignment.
Import QZy Qcjn Qcji QSR QbKx QcH Qio QXH QYy.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM Qak QdF QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 Qap QUS QDI QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QbKx QhA QDI QcH Qa0 Qbm QbKy QcbB.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitw s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaL dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qcjo.
Module Qcjp.
Import Qcji QY1 Qcjo QbL2 QFM Qcu QaG Qw3 QRx QRj QXH Qig QLH Qaca QbL1 QYy Qaq.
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
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS QaD QaT Qa9 QQ QN QT QJ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qx9 QAm Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QQ QJ Qr5 Qaq QaH QfF QkY QcK QaD Qb3 Qas Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT.
Import QGS QJm Qcb9 Qa9 Qap QUS Qaq.
Import extra.
Import QaT Qat QhA Qag QcbB.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YAt s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End Qcjp.
Module Qcjq.
Import Qcji QY1 QnT QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qcjq.
Module Q5l.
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
Import QZ QRw Qaa QaE Qx2 QnT QR8 QN Qau Qat QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR QAq QZM.
Import Qb0v Qb90 QaL QbE QSR Q5T.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->YqH e tx fence ->YeV tx log site/\YqH site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(Yne e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(Yitt e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YN7 e site bs tx msg fence first hp top owns key 64 low Group H Last Grow ltac:(right;split;lia) (or_introl Owned)Bs Ts D B Start(or_intror Prefix)Keep Links).
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhU log i)off=Yl e(YhU log i)off).
{ intros i off Lt Fit.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeY4 e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YCN e hp r b len T Seg)as(L&Width&Upper).
destruct(YY2 off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybv e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yan e tx(record_offset spec)(Yo r))by(split;[exact Dom|now rewrite Off]).
pose proof(Yebt e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)key 64 b len Owned Seg)as Away.
pose proof(Yebt e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T) (n2w 88) (w2n bs+80-88)b len Prefix Seg)as LowGap.
unfold YU in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold YD in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&k&val&Cell&K&V&off&I&Dom&Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Q5l.
Module Qcjr.
Import Qcji Q5l Qcjq QcbF Qw2 Qio Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ QaE QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK QkM Qeu Qak QdF QaD Qae QfA Qb3 Qas Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QKM QUS Q2H QDI Qaq Qbo Qc7.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Qcjr.
Module Qcjs.
Import Qcji Q5l QnT Qcjq QcbF Qw2 QhW Qio QfF Qaj.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qx9 QAm Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qcjs.
Module Qcjt.
Import QcbK Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcjr Qcjs QaE QRx QYy QKM QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q Qgk Qln QcK QXH Qv7 Qcu Qak Qag Qaq QGS QfO Qht QsQ QJ Qch Qig QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qb3 QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QfO QkY QfF QY QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached YaA after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->delegation_journal after frame -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Qcjt.
Module Qcju.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qag QcK Qaa Qap Qht QQ QaH Qgk QAi QJ QfO QkY QfF QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QGS QbJ6 QXd QyN Qo3 Qav.
Local Example delegation_ws:keeps_key(strlit "ws")YmX YcL=true.
Proof. vm_compute;reflexivity. Qed.
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:mapped call ->YH ev ->owns fence(w2n first-w2n fence) ->reached YcL call Yg9 head ->Yn call written ->YU7 call head written ->Data call -> (registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep) ((Gr&Ix) & (Cold&Cache) &Fields)Scan.
pose proof(proj1(proj1 Scan))as(top&os&fs&wm&Ptr&A&Max&_).
unfold Yn in H,P,Q;rewrite H in P;injection P as<-.
unfold Yn in Ptr;rewrite Ptr in Q;injection Q as<-.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48 H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+intros k[-> | ->];apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
- refine(YwO call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
+unfold Yl;apply Keep;right.
destruct Rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yq by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End Qcju.
Module Qcjv.
Import Qau Qaj Qap QFM QaD Qas QhN Qgk QaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhA QRU QbL9 QfK Qc7 QZ Qag Qch QbJ0 QbL5 QyU Qw3 Qb41 Qb40 QRx QFM Qaw QcK Qb3 Qcu Qan QaG Qah Qht QacY QaV QQ Qdg Q2H QbKz QbL4 QbKv QbKy QRj QS7 QbKw QEs Qb4A QKM Qac Qai Qbr Qig QbLG Qaq QJ QaU QbL7 QtS QfO QkY QfF QY QN QG Qaz Qak QdZ QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth call frame msg tx log buf dir floor fence first packet stop w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let owns:=Yai(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Yds bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN call ->YF call frame ->Yl call frame 112=Word msg ->Ytl call msg bs ->Yl call frame 168=Word w ->YAt call msg w ->w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->lower<=clock(snd(evaluate(YaN,call))) ->scan call -> (forall q name xs u p loc sh r z,Yzw name=true ->name<>strlit "memcpy" ->Y5c q name=true ->YJ q name xs ->reached YaN call q u ->QJ.entry_call u name xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yah r ->YF sub frame ->scan sub ->scan z/\forall a,Yjq pl bo a ->memory z a=memory sub a) /\ forall gate,reached YaN call YBa gate ->Yfoc gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo Origin Root Layout To Eq Entry Active L AtCall HandleCall(FieldCall&HeadCall)MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Mc);apply(Ycr call frame _ Mc(proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,Yzw name=true ->name<>strlit "memcpy" ->Y5c q name=true ->YJ q name xs ->reached YaN call q u ->QJ.entry_call u name xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yah r ->YF sub frame ->scan sub ->scan z/\forall a,Yjq pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(Ybz YaN call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(YaP _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in*;cbn[set_locals dec_clock set_clock clock]in*;lia. }
pose proof(Yd7c start u q xs lower M(Yaa _ _ _ D)U P H Seen TimeU)as Arena.
exact(YfoU u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Seen)Arena En Ex Out Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(Ybz q u q u name xs p loc sh(reached_root _ _)H En)as Called.
refine(Yepa u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Seen)W NoCopy OtherName H En Ex Out ltac:(lia)Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib&Nw&Bound).
destruct(proj1(proj1 Gw))as(hp&os&fs&ws0&Ptr&Al&Max&BsRoom&TxRoom&FenceRoom&MsgRoom&FirstRoom&_).
pose proof(Yk3 bs ltac:(lia))as KeyStart.
exact(Yep5 input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D(reached_trans _ _ _ _ _ _ Root Rel)Nw Bound Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(Ybz YaN call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(YfoS a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After)) (wrapper_path_key input ctxt s0 k lower YaA after msg packet inner a D Origin After)PlBs KeyBo KeyArr ltac:(lia)Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet&SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_<-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(YfoQ start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M(reached_trans _ _ _ _ _ _ Root After) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a D Origin After)Ec R Good Gr). }
assert(ColdOrWarm:((tab=QhA.Yt1 \/tab=block_reads) /\YfoH a bs) \/tab=warm_addresses \/~YfoH a bs).
{ destruct(classic(YfoH a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable&Low)|Rest].
{ subst inner g;destruct Hc as[_<-].
exact(YfoK a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested))ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(Yfox q name xs W Outer H).
exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ Mc V))W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=QhA.Yt1 \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:Y19 q=true).
{ pose proof(Yfoh call u frame msg bs q name xs(proj1 Mc)Active(Ycr call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H)as Cold.
change(Yeoe q=false)in Cold;unfold Y5c in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(Y19 q);auto;discriminate. }
apply Away;subst inner;exact(YfoM call u a frame msg bs q name xs p loc sh _(proj1 Mc)Active(Ycr call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(Ycr call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl).
assert(Keep:forall a,Yfok frame msg w a ->memory gate a=memory call a).
{ refine(proj2(Yfor call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns Mc Active(proj1 Layout)Cells Ext ltac:(lia)_ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen(Gr&Words)Equery RunQ FlowQ.
unfold Yfoi in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(Yfoh call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(YeoM call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ Primary)as(ptr&NamedQ&LoQ&HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(Ybz YaN call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(YaP _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:YF(set_locals l1(dec_clock us))frame).
{ unfold YF;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mc)dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(Yz2 us(set_locals l1(dec_clock us))bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl ltac:(left;left;right;auto)Gr). }
destruct(Yfoo qs fn argv Primary HereQ)as(WQ&NoCopyQ&OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(YfoL qs fn argv Primary HereQ)as(NameQ& ->).
destruct(YeoT us fn b1 l1 sh1 ptr(strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_&KeyQ).
assert(SlotQ:Yl(set_locals l1(dec_clock us))msg 152=Word w).
{ unfold Yl;change(memory us(msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq&osq&fsq&wsq&_&_&MaxQ&BsEnd&TxEnd&FenceEnd&MsgEnd&QEnd&_).
pose proof(Yk3 bs ltac:(lia))as KeyStart.
assert(Frames:forall a,Yfok frame msg w a ->memory t1 a=memory us a).
{ refine(YfpB input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M(reached_trans _ _ _ _ _ _ Global Inside)Mu Primary HereQ Equery KeyQ LoQ HiQ(proj1 Layout)SlotQ ltac:(lia)Ext Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo KeyBo KeyArr ltac:(lia)U P _ _ _ RunQ FlowQ ltac:(lia)SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower YaA after msg packet inner0 u1 D Origin(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read u1 pl D Origin(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(Yfha start after depth u1 frame(proj1 M) (reached_trans _ _ _ _ _ _ Root To)Eq Layout(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold YAt,Yl in*;split;[|split];rewrite Keep by(unfold Yfok;auto);assumption.
Qed.
Lemma gate_ownership {F}(s:state 64 F)bs tx msg fence first owns(base:word 64->N->Prop) (bo arr packet stop:word 64):Y7 s bs tx msg fence first owns -> (forall b len,base b len ->owns b len) ->owns(YE bs)(Yds(YE bs)arr) ->owns packet(w2n stop-w2n packet) ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->Y7 s bs tx msg fence first(Yai(fun b len=>base b len \/ (b=bo/\len=Yds bo arr))packet stop).
Proof.
intros(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&Bl&Tr&Wa& (Gr&Distinct) &ND&Bounds)Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready&Avoid);split;[exact Ready|].
intros b len c l[[Base| (-> & ->)]|(-> & ->)]Seg.
+exact(Avoid _ _ _ _(Sub _ _ Base)Seg).
+destruct(Avoid _ _ _ _ Big Seg);unfold Yds,YU in*;[left|right];lia.
+exact(Avoid _ _ _ _ Pack Seg).
- intros b len[[Base| (-> & ->)]|(-> & ->)].
+exact(Bounds _ _(Sub _ _ Base)).
+pose proof(Bounds _ _ Big);unfold Yds in*;lia.
+exact(Bounds _ _ Pack).
Qed.
End Qcjv.
Module Qcjw.
Import QdZ Qan Qcjv QhN Qai QkY QS7 Q7D Qm6 QbL0 QcbK Qbk QEs QYy QLH QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q Qgk QcK QXH QCX Qaq QGS QJ Qch QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qm6 Qbk QaG QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition initial_dispatch_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->Data frame call ->Data frame y/\forall w,Yl after frame 168=Word w ->YAt after msg w ->w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->forall a,Yi4 frame msg w a ->memory y a=memory x a).
Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YE bs)(Yds(YE bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yl after frame 112=Word msg ->YdH after frame msg ->Ytl after msg bs ->YQp after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yl depth frame 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Facts:Ytl en msg bs/\Yl en frame 168=Word w/\YAt en msg w).
{ refine(Yfon depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yl;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yl in*;rewrite Mem;auto.
- unfold YAt,Yl in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YfoV depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(Ybz Ya4 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd2Q depth x frame msg te q(proj1 Md)Cur(Ycr depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbH _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qcjw.
Module Qcjx.
Import Qcjh QY1 Qcji Qcjt QaE Qcju Qcjw QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Qm6 QbL0 QcbK QEs QYy QLH QZy QhA QcbE QcbF Qas QUS Q0q Qgk QcK QXH Qak QGS QJ Ql4 QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qm6 QU QaG QQ QaH Qdg Qgk QAi Qac Qbr Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->Ytl after msg bs ->YQp after msg stop ->YdH after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YfoV depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Ybz Ya4 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call frame 112 msg Active(Ycr call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ytl call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdZ raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yitn call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Qcjx.
Module Qcjy.
Import Qcji Qab.
Import lemmas.
Import QGS QY1 QOt QSR QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qap Qbk QaG QaV QQ QaH Qdg Qgk QAi Ql4 Qaq QJ Qaj QkY QfF QaR QN QG Qae Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma same_journal(s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeV tx log s ->YqH s tx fence ->YeV tx log t/\YqH t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp&old&fresh&warm&Ptr&_).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem depth_replay(after depth finish handler:S)v:Y7 after bs tx msg fence first owns ->YeV tx log after ->YqH after tx fence ->reached YaA after Ya4 depth ->Yx depth=Yx after ->mapped depth ->YF depth ev ->YH ev ->Yer ev ->D depth ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,depth)=(YdZ true v,finish) ->lower<=clock finish ->Yj handler=Yj finish -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J call ->J y) ->YeV tx log handler/\YqH handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbH _ _ _ _ Hit) (Qbk.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F&Links&Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yx Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qcjy.
Module Qcjz.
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
Import QZ QRw Qaa QaE Qx2 QnT QR8 QN Qau Qat QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOt Qby QaR QAq QZM.
Lemma Yitx {F}(e site:state 64 F)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->table_heap_frame e site hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->YeV tx log site.
Proof.
intros Group[H Last Al[Grow _]Bs Ts D B Keep]Below Key(Links&OldJournal).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yne e h hp Ptr H)as Eq;subst h.
split.
- refine(Yf2F e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia) (or_intror eq_refl)Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhU log i)off=Yl e(YhU log i)off).
{ intros i off Lt Fit.
destruct(YzS log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeY4 e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YCN e hp r b len T Seg)as(L&_&Upper).
unfold YD in In;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcjz.
Module Qck0.
Import QfL QRV.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaw5 Qadl Qadk Qdg QaG Qap Qa4 ProtectedGlobal QU QaB QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QAm QcHl Qas QT Qdv QzU QQ QJ QcWo QcG QN Qau Qae Qak Qcp.
Open Scope N_scope.
Import alignment.
Import Qup.
Import QcdH QaA Q0G.
Local Example restore_keeps_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:mapped h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->Yav h ->YbW bs tx log bo arr floor ->Yks h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->cache_journal_clear h bs arr tx log ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior&Live&Floor)Clear Eval Init.
destruct(YdCp h t _ Eval)as(err&Err).
destruct(YdCo h t _ Eval)as(_&EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaG journal_call Yzq h t _ eq_refl EndRun)as(u&Call&Rest).
pose proof(YI _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet/\YF u child/\locals u=locals h).
{ destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&value&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in*.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior Mh(Ycc h en eq_refl Links)Bounds(YLw h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(Ypm en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late count i hp r N Lt Slot H(Yv5 en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YF z child);unfold YF.
rewrite(YbU(strlit "ev")_(YbM(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables) &Evu&Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbU k _(YbM k 4)Yzq(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YeF9 u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 u t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yjd u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Yl7 u hp world item Low Ready b len Reg)as Fit.
unfold YD in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhpo u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End Qck0.
Module Qck1.
Import Qdw Qaj.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qas QT QcK Qil Qap QiK QJ Qab Qcb4 QcG QkY QcHf QN Qae Qby.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qx9 Qcb8 Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QJm QJS Qae.
Import alignment.
Import lemmas.
Import QcDz Q9N QcDy QbJ6.
Lemma Yity(s en after:S)bs tx msg fence first packet stop h owns:YaV s bs tx msg fence first owns ->Yej7 s bs tx fence ->table_heap_frame s en packet stop ->table_heap_frame en after h h ->Ydl after tx.
Proof.
intros(p&_&_&_&H&_&_&_&Tx&Fm&Mf&Fp&_)Cold[Ptr Top _[Mono _]_ _ Dom Byte Keep] [Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as<-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as<-.
pose proof(Yhif s bs tx fence p Cold H ltac:(lia))as R.
pose proof(YHz s en tx p stop R H Top Mono Dom Byte ltac:(lia)Keep)as Mid.
exact(YHz en after tx stop stop Mid Top Th(N.le_refl _)D B ltac:(lia)K).
Qed.
Lemma Yitz(after call head:S)tx written:Ydl after tx ->Yx call=Yx after ->memaddrs call=memaddrs after ->be call=be after ->Yn call written ->w2n tx+72<=w2n written ->YU7 call head written ->Ydl head tx.
Proof.
intros Rd Eq D B H Fit(_&Dh&Bh& (hp&top&Hp&Ht&Le) &Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as<-.
assert(Ha:Yn after written)by(unfold Yn;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:Ydl call tx).
{ refine(YHz after call tx written written Rd Ha H(N.le_refl _)D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(YHz call head tx written top R H Ht Le Dh Bh Fit(fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qck1.
Module Qck2.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP QAm QnY Qhe QQF Qcr.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Definition cache_below(s:S)cut:=forall world item,Yay s world item ->YbY s cut world item.
Lemma cache_below_seed(s:S)cut:Yn s cut ->cache_below s cut.
Proof.
intros H w i(h&Ptr&_&_&_&Ready).
pose proof(Ydo s cut h H Ptr)as ->;exact Ready.
Qed.
Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop):Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->w2n bs<=w2n cut ->w2n cut<=w2n hp -> (forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->YikW s t bs tx msg other ->cache_below s cut ->Y7 s bs tx msg fence first other ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->cache_below t cut/\Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(YA4 s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:Yay t world item).
{ pose proof Live as(_&_&_&_&Low&_).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low(YA4 s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Ycm t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
pose proof(YhiN s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qck2.
Module Qck3.
Import QcC Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN Qab QJ.
Open Scope N_scope.
Import Qa9 QcF QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QAm Qhe.
Import Parameters.
Import Qcdh QcDi.
Import Qck2 Qcb9.
  Lemma Yiu0(s t:S)cut world item:cache_below s cut ->Yay s world item ->Yay t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_&_&_&_&_&_&_&_&_&_&_&Limit&_).
destruct New as(_&_&_&_&_&W&Slot&B&Room&Base&Width&Stride&Min&K&N&O&_&Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.
Lemma Yiu1(s t:S)cut world item bs:cache_below s cut ->Yay s world item ->Ycm s world bs ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->cache_below t cut.
Proof.
intros Low Old(_&_&_&tab&_&_&_&_&Eq&Span&_)G Keep w i New.
pose proof Old as(h&_&_&_&_&Key& (_&Field) &_&Room&Ready).
pose proof New as(top&_&_&_&_&Key' & (_&Field') &_&_&Ready').
rewrite G,Key in Key';injection Key' as<-.
unfold Yl in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite Yq by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->YQU t(Yo item)j=YQU s(Yo item)j).
{ intros j J;unfold YQU,Yl;rewrite Keep;[reflexivity| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite<-(YrX t top i(YaQ t top i Ready')),<-Addr.
rewrite<-(YrX s h item(YaQ s h item Ready))at 2.
unfold YEc;repeat rewrite Word by lia;reflexivity. }
subst i;exact(Yiu0 s t cut world item Low Old New world item New).
Qed.
End Qck3.
Module Qck4.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QQ Qab QJ Qae.
Open Scope N_scope.
Import Qa9 QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QAm.
Import Parameters.
Import Qcdh QcDi.
Import Qck2 Qcb9.
Import Qck3 Q7D QkY Qan Qgn QdZ QbJ6 QyN Qo3 Qav Qag QQ Qaj.
Definition auth_band(start:S) (bs a:word 64):=w2n a+8<=w2n bs/\w2n YG<=w2n a/\Yis start a/\Ybe start a.
Lemma auth_band_cases(start:S)bs pl bo frame msg tab a: (Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a -> (Yjq pl bo a \/Yi4 frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.
Local Example auth_ws:keeps_key(strlit "ws")YmX YcL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:mapped call ->Yx call=Yx after ->Yn call written ->YU7 call head written ->w2n bs<=w2n written ->reached YcL call q u ->process_cache_exit start after bs arr tx msg fence first packet -> (forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_&_&_&_&Words)Bound Path(world&item&owner&bytes&_&_&_&_&Work&Place&Live&_)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yn after written)by(unfold Yn in*;now rewrite<-G).
refine(Yiu1 after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+destruct Work as(Front&_& (digits&Hp&Early) &nib&Nib&NibEarly).
split;[exact Hi|split;[lia|split]].
*intros d Hd;unfold Yn in Hp,Hd;rewrite Hp in Hd;injection Hd as<-;lia.
*intros k K;rewrite Nib in K;injection K as<-;lia.
Qed.
End Qck4.
Module Qck5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import QKD QfO QtS Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTb QaR QcDT.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.
Local Definition Inv(s:S):=layout s/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
  Definition reserved_loop_live u:=Inv u/\Data u.
Theorem reserve_loop(s:S)fresh:reserved_loop_live s ->Y7 s bs tx msg fence first fresh -> (Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a) /\ depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp&a0&b0&X&H&A&Cap&Pair&Bound&Pre&Cov&RC&Idx) & ((RT&Cat) &Sep) &Tb&Wt) &_&Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&O&R&W&Group&_).
unfold Yn in Ptr,H';rewrite Ptr in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yxk s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yxk s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(Yxk s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A&C);split.
- destruct A as(L&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yn t h)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(Ywj s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s/\Data s.
Proof.
intros((L&Rest) &Dat);exact(conj(conj(YfpL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qck5.
Module Qck6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ QT QcK QyN.
Import QpI SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QsI Qe0 SiteTracker QJ.
Import QaM QpI Qmv QT Qab.
Import SourceSemantics Parameters.
Import Qlc QcK.
Open Scope N_scope.
Import QcDJ.
Definition Yiu2 f:=YLN f&&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma Yiu3 f:Yiu2 f=true ->YLN f=true/\f<>strlit "validate_authorization_checks".
Proof.
unfold Yiu2;intros W;apply andb_prop in W as(A&N);split;[exact A|intros ->;discriminate N].
Qed.
End Qck6.
Module Qck7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import Qmv Qad.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u/\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma loop_live_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A&C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
End loop.
End Qck7.
Module Qck8.
Import Qck4 Qck5.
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
Import Qas QcC Qat QbV Qa0 QfS Qae QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Qab QJX QJs.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QaR Qae Qas QZ QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae QcC.
Import QGS QJm Qcb9 Qa9 QUS Qa0 Qck7 QVk QkY Qap QcbB.
Import Q9N QcbA QsA QZM QbV.
Open Scope N_scope.
Theorem Yiu4 {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ydl s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Ydl t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QZM.Yne _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YqA _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhid off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:Yl s tx(record_offset spec)=Word(Yo kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Ycm2 t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(Yihi s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
Lemma YDt {F}(s t:state 64 F)tx:Ydl s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ydl t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yn;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yl;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qck8.
Module Qck9.
Import QOt QSR QY1 Qcjy QaE QnT Qaz Qck8 Q9N QcDy Qca QbK Qf5 Qdb Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS QfO Qht Qad Qae Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4B Qbf Qaj Qab QUz Qaq QaU Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qck7 QKD QVk.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check YuS account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeV tx log u/\YqH u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Yfm(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDt s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,YuS q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YHz sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YVC input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yez body call Live body).
{ refine(Y3E body call Live(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(Ybz body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Yep6 body call Live lower YuS account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qck9.
Module QckA.
Import Qah QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qag QQ QG Qaf QJ Qaq Qac Qae QaV QbNP QaS Qan QbI QbKU Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeI Qmf QBq Qo3 Qav Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition Yiu5(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority") |_=>false end.
Local Example observe_recovery:Ydsy Yiu5=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")YmX Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiu6 input ctxt s0 k(x t:S)site args b ls rt o hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->Yn entry hp ->w2n hp<=w2n Yy -> (forall a,w2n YG<=w2n a ->Yis start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\ (forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mark:Yiu5 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Ydt0 start x Yiu5 site M(Yaa _ _ _ D) (YHD _ _ D)observe_recovery Mark G)as(digits&Hp&W&_).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:YaJ(w2n a+8)(globals entry))by(exists hp;auto).
refine(Yfv3 start entry a digits M(Yaa _ _ _ D)Re Al8 Sp(Dig _ Hp)_ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Re)) (eq_refl:keeps_key Yiu YNl Ylz=true)Path));exact W.
- intros a High;exact(Yh0 Ylz entry a Cx(Yfmq input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,entry)Cx recovery_ws _ _ Run).
Qed.
End QckA.
Module QckB.
Import Qck9 Q5l Qa4 QnT QSR Qaz Qck8 Qck4 Qat Qah QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaV Qan Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNR QbJe QXv QaR QKD QVk QkY Qa9.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->Yjf entry written second ->loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yiu6 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof(Yv7 entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yo(auth_row written a0))with written in L;lia. }
destruct(Yfjr entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbU _ _(YbM _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End QckB.
Module QckC.
Import QeB QbLN Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT QpZ.
Open Scope N_scope.
Import Qkv Qmu QiL QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QJq QlO QeX Qe2 QKz Q0I Qb4T.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w Qw6 Qek QeX Qb4T QY3 Qht Qb3p QbLM Qk3.
  Theorem Yiu7 {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns warm ->List.NoDup(map Yo warm) ->YC0 s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yo row=dst ->YaB s hp row) ->Ycg 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=YxX parts hp top in w2n hp<=w2n top/\YpJ hp parts records zones more records zones/\YcW t top dir more records zones/\ YC0 t top more records zones msg/\List.Forall2(YaU t msg)message_access_rows later/\ Ydn t top owns later/\(forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall b len a,YeW s hp dir parts records zones b len ->YD b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(YeZQ s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yo item))in S;change(Yaw item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yo item<>Yo r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,YcI key(Yaw item)x ->exists b len,Yop owns rest b len/\YD b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yepi s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaU t msg)message_access_rows(Yd7 item arrays::rest)).
{ apply(YYc t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Yd7 item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(Y1i hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Yd7 item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT QpZ Qkv Qmu QiL QdO Qb5 QGd.
Import alignment.
Import QBC QaJ QaD QJq QlO Qe2 QKz Q0I QcH Q8w Qw6 Qek QeX Qb4T QY3 Qht Qb3p QbLM Qk3 QbLN QbLO QbLP.
Import words alignment.
Import Qawo Qat Qa9 Qau QeB Qmu QdO QiL QEf QGd QQ QT QJ QU Qae Qad Q2U QaJ QcH.
Import Parameters.
Import Qat Qpl Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QBC QaJ QaD QKz Qax3 QcH Qek Q0I QbLQ QbLR QbLS QTp QlO.
Open Scope N_scope.
  Theorem Yiu8 {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaB s h target) ->Ycg 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbA t msg) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(YfpX s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>(YcP parts records zones packet bytes/\YC0 t top parts records zones msg) /\ (forall b len,YeW t top dir parts records zones b len ->X b len)).
assert(After:YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(YfpW s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfpa s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=YfpZ owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Q:Ycg 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. }
destruct(Yiu7 s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells).
exists top,(YxX parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YeZN s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YxF s t hp top dir parts(YxX parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yenb t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QckC.
Module QckD.
Import QcE1 Qmv QQs QDU.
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
Import Qas QcC Qat Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ Qb5 Qbh QaR QiN QdO QdY QcG Qab QJX QJs Qb3 Qad.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau Qae Qb3 Qas QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import QGS QJm Qcb9 Qa9 Qad QUS Qck7 QbLJ QVk QkY Qap QcH QcbB QfO Qht QcDT QbLf QZM Qs2 QbLj Q9Y QkM Q0I QdY QcC Qbh Qlq QSw.
Open Scope N_scope.
Import Qax3 QcbD QgR QckC QKD Qlq.
Theorem Yiu9 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->Yl s msg 152=Word dst ->Yl s dst 72=Word(n2w 0) ->w2n key+20<=dimword 64 -> (forall x,YcI key(20)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ Yl t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(20)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Strong:forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaB s h target).
{ intros h target P R E;apply(Yiho s h target R);now rewrite E. }
destruct(Yiu8 s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo)Slot Strong(conj Fit QKK)M T Kk V Run)as((RCt&Ixt) &FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yne s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_&SlotI) &Dw&_).
change(Yl s msg 152=Word(Yo item))in SlotI;change(Yaw item=20)in Dw.
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
assert(Q:forall x,YcI key(Yaw item)x ->exists b len,Yop K((os++fs)++rest)b len/\YD b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeGp s t hp K(os++fs)item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence)H Al Cap(Strong hp item H Ri Ai)GK Run)as(top&arrays&Ht&At& (Sp1&Sp2) &Origin&Rm&G2&_).
set(mv:=Yd7 item arrays)in*.
assert(Am:Yo mv=dst)by exact Ai.
pose proof(YaQ t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs(item::rest)item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&HPcat&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yne s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yo index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+rewrite<-Ai;exact(YcUX t top _ _ _ _(proj2(proj2(proj2 Rm)))).
Qed.
End QckD.
Module QckE.
Import Qck8 Q9N QcEL Qck4 Qw2 Qck5 QckD.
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
Import Qas Qat Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Qab QJX QJs Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau QfA Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 Qad QUS Qck7 QVk QkY Q7D Qap Qaa QcH Qek QcbB QfA QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Y7 s bs tx msg fence first Kx ->Ycg 20 Kx key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Ydl s tx ->live t/\Ydl t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Slot:Yl s msg 152=Word tab).
{ unfold Yl;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yl s tab 72=Word(n2w 0)).
{ unfold Yl;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ Yl t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(Yi6 s bs tx msg fence first owns _(proj1 Sc) (Yi6 s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcI key 20 x ->exists b len,(Kx b len \/R b len) /\YD b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct(Yiu9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yiu4 s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhjA t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YD;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+exact(eq_trans Warm(eq_sym Free)).
+apply Mw;lia.
+apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QckE.
Module QckF.
Import Qck8 Q9N QcEJ QcEK QcEL Qck4 Qw2 Qck5.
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
Import Qas Qat Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Qab QJX QJs Qek Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau Qae QfA Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import QGS QJm Qcb9 Qa9 Qad QUS QcbA Qck7 QVk QkY Q7D Qap Qaa Qnc QcH Qek QcbB QfA QbZ QfO Qht.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->List.In row(YCi(Some block)) -> (if block then True else List.In(record_offset row)[8;24;40;56]) ->Yl s(YM9(Some block)bs tx msg)(record_offset row)=Word dst ->Y7 s bs tx msg fence first Kx ->Ycg(record_key_size row)Kx key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Ydl s tx ->live t/\Ydl t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ (forall h r,Yn s h ->Ybl s h r ->Yl s msg 152=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(Yi6 s bs tx msg fence first owns _(proj1 Sc) (Yi6 s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcI key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YD b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct block.
- destruct(Yhj9 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(Yhj7 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yen t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yiu4 s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhjA t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YD;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yl s msg 152=Word(Yo r))in Sl.
assert(E:tab=Yo r).
{ unfold Yl in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yo r)88)by(left;auto).
pose proof(YSc s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YD;rewrite Yq by lia;lia.
+apply Mw;lia.
+apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End QckF.
Module QckG.
Import Qck8 Q9N Qck4 Qck5 QckE.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 QUS QDI QcbA Qb4Y Qa0 Qbm Qck7 QVk QkY Q7D Qap QcH Qek QcbB QfA QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI QckF.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->live call/\Ydl call tx -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->live z/\Ydl z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z true YaL dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End QckG.
Module QckH.
Import QckG Qcjn QOt QSR QbZ Qcji QcbA Qck8 Q9N Qck4 Qck5 QckE.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 QUS QDI QcbA Qb4Y Qa0 Qbm Qck7 QVk QkY Q7D Qap QcH Qek QcbB QfA QbZ QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI QckF.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Ydl call tx) ->YeV tx log call ->YqH call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->(live z/\Ydl z tx) /\YeV tx log z/\YqH z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YM9 side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaL) /\Ycg(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeV tx log z/\YqH z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yi6 call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaL Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End QckH.
Module QckI.
Import Q67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qaa Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaa FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal Qa4.
Import Qae QB3 Qbj QaA Qaa Qad Qr7 Qbe QJ.
Import lemmas.
Import Q7g.
Import extra.
Import QaY QcB QaQ Qat Qa9 Qs0 QJl Qab Qb5.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Theorem YiuA {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdO q rest c last ret(YnG q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydh c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbU k _(@YbM F k 6)deposit_hash_statement(All k K)c u None(YN _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfrd c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Import Q7g.
Import extra.
Import QbMI QajP Qby QbMH Qab Qtb.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiuB {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y2s,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y2s s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y2s in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest s _ _(YnG q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y2s s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(YdbW s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest u _ _(YnG q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybj u _ _ _ Au)).
destruct(ProofBatch0088.QbMH.YfrV u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yac hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest v _ _(YnG q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydh v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Yqg _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Yl4(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3e s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbU key _(YbM key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yac hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QckI.
