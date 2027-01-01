From Candidate Require Import ProofBatch0065 ProofBatch0090 ProofBatch0054 ProofBatch0067 ProofBatch0060 ProofBatch0035 ProofBatch0021 ProofBatch0000 ProofBatch0055 ProofBatch0024 ProofBatch0012 ProofBatch0007 ProofBatch0002 ProofBatch0051 ProofBatch0040 ProofBatch0011 ProofBatch0013 ProofBatch0003 ProofBatch0137 ProofBatch0070 ProofBatch0039 ProofBatch0020 ProofBatch0001 ProofBatch0006 ProofBatch0047 ProofBatch0159 ProofBatch0156 ProofBatch0155 ProofBatch0098 ProofBatch0025 ProofBatch0144 ProofBatch0023 ProofBatch0064 ProofBatch0169 ProofBatch0068 ProofBatch0026 ProofBatch0043 ProofBatch0059 ProofBatch0010 ProofBatch0046 ProofBatch0034 ProofBatch0053 ProofBatch0069 ProofBatch0049 ProofBatch0075 ProofBatch0061 ProofBatch0074 ProofBatch0073 ProofBatch0077 ProofBatch0014 ProofBatch0045 ProofBatch0032 ProofBatch0076 ProofBatch0029 ProofBatch0085 ProofBatch0093 ProofBatch0079 ProofBatch0128 ProofBatch0044 ProofBatch0095 ProofBatch0130 ProofBatch0129 ProofBatch0091 ProofBatch0056 ProofBatch0062 ProofBatch0154 ProofBatch0041 ProofBatch0019 ProofBatch0018 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0120 ProofBatch0119 ProofBatch0139 ProofBatch0170 ProofBatch0153 ProofBatch0152 ProofBatch0163 ProofBatch0173 ProofBatch0160 ProofBatch0004 ProofBatch0017 ProofBatch0164 ProofBatch0005 ProofBatch0162 ProofBatch0052 ProofBatch0022 ProofBatch0037 ProofBatch0036 ProofBatch0015 ProofBatch0042 ProofBatch0063 ProofBatch0008 ProofBatch0161 ProofBatch0157 ProofBatch0028 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0038 ProofBatch0171 ProofBatch0168 ProofBatch0165 ProofBatch0151 ProofBatch0082 ProofBatch0084 ProofBatch0089 ProofBatch0092 ProofBatch0066 ProofBatch0058 ProofBatch0057 ProofBatch0125 ProofBatch0138 ProofBatch0081 ProofBatch0123 ProofBatch0134 ProofBatch0099 ProofBatch0083 ProofBatch0106 ProofBatch0100 ProofBatch0126 ProofBatch0080 ProofBatch0140 ProofBatch0142 ProofBatch0122 ProofBatch0133 ProofBatch0121 ProofBatch0116 ProofBatch0086 ProofBatch0132 ProofBatch0158 ProofBatch0097 ProofBatch0088 ProofBatch0143 ProofBatch0072 ProofBatch0104 ProofBatch0050 ProofBatch0071 ProofBatch0078 ProofBatch0118 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0124 ProofBatch0131 ProofBatch0135 ProofBatch0101 ProofBatch0117 ProofBatch0127 ProofBatch0112 ProofBatch0113 ProofBatch0111 ProofBatch0141 ProofBatch0167 ProofBatch0103 ProofBatch0148 ProofBatch0166 ProofBatch0136 ProofBatch0149 ProofBatch0096 ProofBatch0094 ProofBatch0102.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Stdlib Require Classical_Prop List Lia Relations ZArith FunctionalExtensionality PropExtensionality.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From InitE Require Parameters.
Module Qdth.
Import QcK Qas.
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
Import Qcmw QbP8 QED Qai QG Qb9 Qah QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QdR4 QhE QFj Qby QTg.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdkG QdR6.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YlUM credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Ykz1 s x ca M Akey Pos R).
Qed.
End Qdth.
Module Qdti.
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
Import QdkG.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qaf Qb9 QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN QhC QaM QaIw QY Qdth QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlUM credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- YlUM _ ?e=>set(en:=e)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End Qdti.
Module Qdtj.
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
Import Qbf QT QU QQ Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Import QdkG.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qcmw QbP8 QED Qai QG Qaf Qb9 Qah QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN QhC QaM QaIw QY Qdth QJ.
Import Qdti SiteTracker QsI Qe0 Qbf Qca.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YlUM credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s -> (withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Run))as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))as C.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YRx _ _=>set(b:=YRx)in*end.
destruct(Qe0.YmD _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(Yb3 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qe0.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qca.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qe0.YGb _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdtj.
Module Qdtk.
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
Import Qcmw QbP8 QED Qai QG Qb9 QiN QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcn1 QbPN Qdo QaM QaIw Qd0 Qdth QJ.
Import Qdti SiteTracker QsI Qe0.
Import Qdtj QYg QdLE.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yaq out(While withdrawal_guard withdrawal_iteration)x/\ withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykhw _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End Qdtk.
Module Qdtl.
Import Qbg Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ QaY QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QRR QXL QXC Qu4 QRu QX5 QX6 Qv0 QXU.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ Qaf Qc4 QJ QN QjP QED Qat QiN QZ Qaa Qas QG QY Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ QWT Qgo.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQr Qdtk Qdtj SiteTracker QsI Qe0 Qca Qgo QbPN.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yh8 u ->reached Yh8 u wb s ->Yj s=Yj u ->Ya s(strlit "pl")pl ->YbR u bo arr pl rows n bs cell ->YcB u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YS9 YeYf Yh8 start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yx6 u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YN _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qe0.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qe0.YGb in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qe0.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qca.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YCq mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YixC b w).
{ apply(Yov mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(YixM s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Yov u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End Qdtl.
Module Qdtm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import Qdtl QdRC Qdm1 QdRE QdGB QdFz QdF0 QUL Qcb Qgo Qac SiteTracker Qp1 Qaq.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem withdrawal_create_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->YbZ wb sys(Yh guestFn_create_ether)wd_credit_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Ykz7 input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yef in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBi _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)Yh8 caller)by exact(reached_trans _ _ _ _ _ _ Rb(Y8 _ _ _ _ At)).
assert(Body:reached Yh8 caller wb sys).
{ rewrite Eq;unfold YJ in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yj sys=Yj caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Ycw 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yj caller=Yj(Ycw 2 sys))by exact(eq_sym Frame).
intros st r t j Path Mt.
destruct(Ykz6 sys st C Path)as(en&locals&ret&L&Ent& ->).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(Yx6 _ _ _ _ _ _ _ _ _ Ms Back Prior) (Yov _ _ _ Back Link)L locals ret Ent)as Cheap.
exact(wd_create _ Mt Cheap r t j).
Qed.
End Facts.
End Qdtm.
Module Qdtn.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr QaW Qbd QatF Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qdta QBZ QdLF Qab QKV Qcx QbT.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->forall st,reached wb sys merge_program st ->Ybq st merge_program QdXi.YlAV).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(Yg3 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed&Base&Bad&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Path)as(p&inc&Mark&Seen&After).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_&_&_&Only);rewrite Only in E.
assert(p=withdrawal_merge)as ->by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(Ykyk inc _(YN _ _ C _ _ Seen)After)as(b&t&Build&Frame&Run&Same&Cl).
destruct(YeAw b t(YN _ _(YN _ _ C _ _ Seen)_ _ Build)Run)as(first&z&Visit&Entry&Loop&Tail&Keep&last&ret&T&F&Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold Ycw in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Ykyf input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)as(Empty&bs&pl&rows&n&bo&arr&tx&log&builder&Group).
assert(Sf:Yj st=Yj z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(reached_trans _ _ _ _ _ _ Root At)).
- change(Ya6(Yj st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Ypx(Yj st));rewrite Sf;exact Empty.
Qed.
End Facts.
End Qdtn.
Module Qdto.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl Qv6 QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qcb SiteTracker Qa6.
Import Qdtg.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Import Qdtm QdSW Qdtn QdSV Qdtd Qdtg QdGB Qcb QdEf Qa6 Qag Qdf QdtY Qb8 QdF0 QdQr.
Local Example keeps:keeps_key(strlit "bs")YdE YaM=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>YlgX(set_clock k s0) ->YbZ QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))) (Yab _ _(Yab _ _(Yl1A Ycn Yei)(Yl1B Ycn Yei)) (Yab _ _(withdrawal_create_price Ycn Yei)(withdrawal_merge_price Ycn Yei))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Ykz7 input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yef in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:YbZ wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkMe(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkBi _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&R0&X&Enter&Eq).
pose proof(Y8 _ _ _ _ R0)as Seen.
pose proof(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs&_&_&Low&High&_).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite<-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(Yx6(Ycw 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior) (Price sys Root)Budget Limit r t j).
Qed.
End Facts.
Eval vm_compute in Qdtg.withdrawal_cost.
End Qdto.
Module Qdtp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN.
Open Scope N_scope.
Import QJ.
Local Opaque evaluate Yi source_work.
Lemma YlgZ {F} root(start:state 64 F)f args ps body ret tail:FLOOKUP Yi f=Some(ps,(body,ret)) -> ~(exists en,reached root start body en) ->YbZ root start(Seq(panLang.Call(Some(None,None))f args)tail) (1+YA(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite YaO in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite<-?YaO in W.
destruct(Yaz YA c s)as[j J];rewrite J in W;injection W as<-.
change(1+j<=1+YA c).
unfold c in J,Site;rewrite YaO in J;cbn[work_layer]in J;unfold YgK in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as<-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as<-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as<-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End Qdtp.
Module Qdtq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdas.
  Local Opaque item_cost.
Theorem wide_work F:@Yb1 F YA(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb1 F YA(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End Qdtq.
Module Qdtr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qa8 Qbx Qdas QJ QkT Qe4 Quq Qpk Qcz Qcg Qvu QdJv Qdat QdW8 Q7t QdJq Qa4x QdW9 Qdtq QdQo QdQp Qff QdJu.
  Local Open Scope hol_string_scope.
Import QdZ6 QdZA Qdar Qdas Qdat Qdtq.
Definition decode_rate:N:=Eval vm_compute in(YA(While records_test records_round)+record_step)/32+1.
Definition list_prices:=YaI(YkYI|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition records_flat:N:=Eval vm_compute in 2*YA(While records_test records_round)+record_step.
Definition grants_flat:N:=Eval vm_compute in 2*YA(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qvu.paid_quote C(Ym4 list_prices 0)list_prices(Ybh l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)).
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(Ym4 list_prices 0)list_prices(Ybh l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst YamS.
Definition versioned_round:=snd YamS.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YA(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YA(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YAb).
Local Opaque list_prices.
Lemma list_prices_sound F:@Ydq F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices.
refine(YlX _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YlX _ _ _ _ _ _(YkYJ F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok Yl8o=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Y8I:YA(While records_test records_round)+record_step<=decode_rate*32/\YA(While grants_test grants_round)+grant_step<=decode_rate*96/\ YA(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid/\ loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YAb=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Yhi root start list_prices.
Proof. intros f ps body sh n D Q;exact(Ydr _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->Ybt C root start q n ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg Q E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma records_loop_paid:Ybt decode_rate root start(While records_test records_round)records_flat.
Proof.
refine(YkYt 0 decode_rate 32 root start records_test records_round record_step(proj1 round_floors)ltac:(lia) (Yri 0 root start records_round record_step(proj1 round_floors) (Ydr _ _ _ _(record_work F))) (proj1 Y8I)_).
intros s v r u _ M H _ _ E R;exact(Yl8f F(dec_clock s)r u M H E R).
Qed.
Lemma grants_loop_paid:Ybt decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(YkYt 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia) (Yri 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Ydr _ _ _ _(grant_work F))) (proj1(proj2 Y8I))_).
intros s v r u _ M H _ _ E R;exact(Yl8g F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Ybt decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof. exact(loop_quote_ok decode_rate[]records_flat(Yh guestFn_decode_access_list)records_paid(While records_test records_round) (no_rate _ _ _) (or_introl eq_refl)records_loop_paid(proj1 quotes_checked)). Qed.
Lemma grants_ok:Ybt decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:YcM decode_rate root start(Ybh rlp_rates))by exact(YkYr _ _ _ _ _ _ _ _ _ access_decl(YkYr _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yky(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkUv decode_rate _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env(YkYr _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Ybt decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid Yl8o(YkYr _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (Yri _ root start Yl8o scan_known(proj2(proj2(proj2 round_floors))) (Ydr _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yl8w F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YVw(globals u)+400<=YVw(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YVw;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(Ytr s h H U),(Ytr u g G V);lia.
Qed.
Lemma rounds_ok:Ybt hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkYt decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Y8I))_).
intros s v r u _ M H _ _ E R.
destruct(YdS versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(YkyL(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Ybt hashes_rate root start YAb hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YAb hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
Print hashes_rate. Print hashes_flat.
End Qdtr.
Module Qdts.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QaW QG Qbd QHj.
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Definition Ylga:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"is_valid_versioned_hashes"]).
Example hashes_unique_check:forallb(YaD hashes_mark Ylga)(functions guestAst)=true/\ Ye1(fun p=>negb(separated hashes_mark Ylga p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ylgb {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s ->reached QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)t ->s=t.
Proof.
intros C A B;destruct hashes_unique_check as[Closed Static].
exact(YdZd _ _ Closed QG.entry_call start(Yh guestFn_is_valid_versioned_hashes)s t C Static eq_refl A B).
Qed.
End Qdts.
Module Qdtt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QaB QcA QbY QT QeT QaX QbN QQ Qac QJ Qaj Qdb QN QG Qak Q71.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa4x.
Lemma Ylgc {F} (start s:state 64 F):mapped start ->reached QG.entry_call start Yn2 s ->exists entry rv mid,reached QG.entry_call start YAb entry/\ evaluate(YAb,entry)=(Some(panSem.Return rv),mid) /\globals s=globals mid.
Proof.
intros M Root.
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylo "validate_header")Ycqe Yn2)by(exact(proj2 U)).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(YgH no_reads Yh3 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists entry,rv,mid;split;[|exact(conj Run Gl)].
eapply reached_child;[exact V|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycqe)b YAb entry).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
End Qdtt.
Module Qdtu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QaB QcA QbY QT Qbl QeT QaX QQ QJ QN Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qcz QPJ Qdy QaM Qcg.
Definition Ylgd:=spine_route(Ylo "execute_block")Yn2.
Definition Ylge:=spine_route YK1 Yjs.
Lemma Ylgf:unique_route Ylgd(Ylo "execute_block")Yn2 YAn/\ spine_check Ylgd(Ylo "execute_block")(Ylo "execute_block")Yn2=true/\ floor_ok(before_mark(Ylo "execute_block")Yn2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylgg:unique_route Ylge YK1 Yjs YaM/\ spine_check Ylge YK1 YK1 Yjs=true/\ floor_ok(before_mark YK1 Yjs)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_room {F} mark ds root p(s t:state 64 F):unique_route ds mark root p ->spine_check ds mark mark root=true ->floor_ok(before_mark mark root)=true ->mapped s ->has_heap s ->follows_route ds root s p t ->room t<=room s/\has_heap t.
Proof.
intros U Ch Fl M H Visit.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 M)Visit))as(last&Prefix&Mg).
pose proof(f_equal snd Mg)as Gl;change(globals last=globals t)in Gl.
unfold room,has_heap;rewrite<-Gl.
exact(YdS _ _ _ _ Fl M H Prefix eq_refl).
Qed.
End Qdtu.
Module Qdtv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QbY QT Qb2D QaX QQ Qac QJ QN QG Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qcz QaM Qcg Qdtt Qdtu Qa4x.
Theorem Ylgh {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaM b ->exists entry rv mid,reached QG.entry_call start YAb entry/\ evaluate(YAb,entry)=(Some(panSem.Return rv),mid) /\ (has_heap mid ->room b<=room mid).
Proof.
intros M R;destruct Ylgg as(B&S&T).
destruct(YeX _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0076.Qb2D.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeX _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylgf as(U&Ch&Fl).
destruct(YeX _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct(Ylgc start s M Visit)as(i&rv&mid&Reach&Eval&Gl).
exists i,rv,mid;split;[exact Reach|split;[exact Eval|]].
intros Heap.
assert(H:has_heap s)by(unfold has_heap;rewrite Gl;exact Heap).
destruct(prefix_room _ _ _ _ _ _ U Ch Fl(path_mapped _ _ _ _ M Visit)H V)as(L&Hc).
assert(He:has_heap en)by(unfold has_heap;rewrite G;exact Hc).
pose proof(proj1(prefix_room _ _ _ _ _ _ B S T(path_mapped _ _ _ _ M Entry)He Path))as K.
unfold room in*;rewrite G in K;rewrite Gl in L;exact(N.le_trans _ _ _ K L).
Qed.
End Qdtv.
Module Qdtw.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Q7t.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcz Qcg QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB.
  Import Qdtr Qb8.
Definition limited {F}(start:state 64 F)cap:=forall b,reached QG.entry_call start YaM b ->room b<=cap.
Definition before_price cap:=hashes_flat+hashes_rate*(251658241-cap).
End Qdtw.
Module Qdtx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx Qa4x Qk5 Qa0B QrR QJ Qhj Qqj QaHS Qa8 QdJJ QdJp QdJY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qfl QdQn.
Import QdsY.
Import Qdsa.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdsV.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaI enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else Yky4 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4y(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yamw si ph eb f.
  Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yh guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YWb(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,fast_pending,Yamw;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Yda(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(Yamm _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start: @YbZ F root start(Yh guestFn_nodedb_build)returning_price -> @Yhi F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Ydr;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdsV.headers_work F)as H;rewrite QdsV.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Ydr;exact(YleI F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Ydr;exact(YkyB F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:YbZ root start(Yh guestFn_nodedb_build)returning_price ->YbZ root start YAb vh ->YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YMu root start _(fast_phase_prices vh si ph eb)_ _ _(YSG _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End Qdtx.
Module Qdty.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab Qaw Qcy Qb6 QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcn QcR Q7t.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcg QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB Qa4x.
  Import Qdtr.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:YjL YAb hashes_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdau.hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkUs _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdty.
Module Qdtz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ Qar Qbq Qaf Qbs Q7G.
Import Parameters SourceSemantics.
Import Qaw Qa97 Qva Qmo QzR QG.
Local Opaque Yi evaluate Yh.
Import QcW Qcz Qcg.
Import panProps.
Import Qac QdH QdPh.
Open Scope N_scope.
  Local Transparent Yh.
Definition YNA:=site Yku1 payload.
Definition Ylgi(p:prog 64):bool:=match p with While _(Seq(panLang.Call _ f _)_)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:Ylgi YNA=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Example hash_exclusions:forallb(YaD Ylgi outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylgj:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylgk:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(Yh guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YNA.
Definition Ylgl {F} (p:prog 64) (s:state 64 F):=forall u,reached p s YNA u ->YZ u.
Definition Ylgm {F} p:=forall s:state 64 F,mapped s ->YZ s ->Ylgl p s.
Definition no_hash:=excludes_site Ylgi outside_hash.
Lemma Ylgn {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->Ylgl p s.
Proof.
intros C E u R;pose proof(YaR _ _ hash_exclusions _ _ _ _ C E R)as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma Ylgo {F} p(s:state 64 F):Ylgi p=false -> (forall q u,child_run p s q u ->Ylgl q u) ->Ylgl p s.
Proof.
intros Off Step u R;destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(a&b&A&B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma Ylgp {F} p:no_hash p=true ->@Ylgm F p.
Proof. intros Q s M _;apply Ylgn;[exact(proj1 M)|exact Q]. Qed.
Lemma Ylgq {F} k sh e p:@Ylgm F p ->@Ylgm F(Dec k sh e p).
Proof.
intros Path s M A;apply Ylgo;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma Ylgr {F} a b:@Ylgm F a -> @Ylgm F b -> (forall s t:state 64 F,mapped s ->YZ s ->evaluate(a,s)=(None,t) ->YZ t) -> @Ylgm F(Seq a b).
Proof.
intros L R Keep s M A;apply Ylgo;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YI;eassumption|eapply Keep;eassumption].
Qed.
Lemma Ylgs {F} a b:@Ylgm F a ->no_hash b=true ->@Ylgm F(Seq a b).
Proof.
intros Left Right s M A;apply Ylgo;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply Ylgn;[exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma Ylgt {F} k sh f args p:Ylgi(DecCall k sh f args p)=false ->outside_hash f=true -> @YaD0 F f -> @Ylgm F p ->@Ylgm F(DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply Ylgo;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply Ylgn;[exact(proj1 M)|exact(YeI _ _ hash_exclusions _ _ _ _ _ _(proj1 M)E Off)]end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Cl);rewrite(proj1 M)in L end.
apply Path.
+match goal with E:evaluate(_,?entry)=_|- _=>exact(YI _ entry _ _ E M)end.
+match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
Local Transparent YNA.
Lemma Ylgu:exists g b,YNA=While g b/\no_hash b=true/\arena_check YA8 b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
  Lemma Ylgv {F}:@Ylgm F YNA.
Proof.
intros s M A u R;destruct Ylgu as(g&b&Eq&Off&Chk);rewrite Eq in R.
assert(I:forall q v,reached(While g b)s q v ->(q=While g b/\YZ v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ax)|Ex];[|right;exact(Yy5 _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>refine(YwS YA8 YK5 _ Chk(dec_clock x)v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|].
exfalso;rewrite<-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque YNA.
Lemma Ylgw {F} f args ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@Ylgm F body ->@Ylgm F(panLang.Call(Some(None,None))f args).
Proof.
intros Decl Body s M A;apply Ylgo;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
Qed.
Lemma Ylgx {F} f ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->arena_check YA8 body=true ->@YaD0 F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(YwS YA8 YK5 _ C(set_locals ls s)t(Some(panSem.Return v))M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first[apply Ylgq|eapply Ylgt;[reflexivity|vm_compute;reflexivity|first[apply Yag8|exact(Ylgx _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|] |eapply Ylgr;[apply Ylgp;vm_compute;reflexivity| |intros st fin M A E;refine(YwS YA8 YK5 _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma Ylgy {F}:@Ylgm F(Yh guestFn_htr_payload).
Proof.
unfold Yh;cbn[guestFn_htr_payload body];repeat route_step.
eapply Ylgs;[exact(@Ylgv F)|vm_compute;reflexivity].
Qed.
Lemma Ylgz {F}:@Ylgm F(Yh guestFn_htr_new_payload_request).
Proof.
unfold Yh at 1;cbn[guestFn_htr_new_payload_request body];do 2 route_step.
eapply Ylgs;[eapply Ylgw;[exact Ylgk|exact(@Ylgy F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first[apply Ylgq|eapply Ylgs;[eapply Ylgw;[exact Ylgj|exact(@Ylgz _)]|vm_compute;reflexivity] |eapply Ylgt;[reflexivity|vm_compute;reflexivity|apply Yag8|] |eapply Ylgr;[apply Ylgp;vm_compute;reflexivity| |first[apply YbLR|intros st fin M A E;refine(YwS YA8 YK5 _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma Ylh0 {F}:@Ylgm F Ypq.
Proof. unfold Ypq,YpZ;cbn[guestFn_main body];repeat main_step. Qed.
Lemma Ylh1 {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->Ylgl YpZ s.
Proof.
intros M Base;change YpZ with(Seq YgO Ypq);apply Ylgo;[reflexivity|].
intros q u St;inversion St;subst.
- apply Ylgn;[exact(proj1 M)|vm_compute;reflexivity].
- apply Ylh0;[eapply YI;eassumption|eapply Yzy;eassumption].
Qed.
Theorem Ylh2 {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YNA u ->YZ u.
Proof.
intros M Base;revert u;change(Ylgl QG.entry_call s);apply Ylgo;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
exact(Ylh1(set_locals ls(dec_clock s))M Base).
Qed.
Theorem Ylh3 {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YNA u ->has_heap u.
Proof.
intros M Base R;destruct(Ylh2 s u M Base R)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End Qdtz.
Module Qdu0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav QG2 QaW QHj QG Qbd Qbs QbN Qdtz QaIw QaIz.
Definition stage(p:prog 64):=match p with Seq a _=>Ylgi a|_=>false end.
Lemma Ylh4:forallb(YaD stage outside_hash)(functions guestAst)=true/\ Ye1(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\ forallb(cut_entry stage Ylgi(fun _=>true))(functions guestAst)=true/\ YfA stage Ylgi(fun _=>true)QG.entry_call=true/\ Ye1 stage QG.entry_call=[Yc8y] /\ no_hash Yc8x=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylh5 {F}(start head u:state 64 F):code start=Yi ->reached QG.entry_call start Yc8y head ->reached QG.entry_call start YNA u ->reached YNA head YNA u.
Proof.
intros C Seed At;destruct Ylh4 as(Closed&Static&Check&Init&Sites&Tail).
destruct(Yfu _ _ _ Check _ _ _ _ C Init(eq_refl:YfA stage Ylgi(fun _=>true)YNA=false)At)as(q&b&Mark&Seek&Next).
pose proof(Yc7 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(YdZd _ _ Closed QG.entry_call start Yc8y head b C Static eq_refl Seed Seek)as ->.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(a&x&Child&Visit)];[discriminate Bad|].
change(child_run(Seq YNA Yc8x)b a x)in Child.
pose proof(YfE _ _ _ _(YN _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaR _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End Qdu0.
Module Qdu1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ Qfj QdH QdKY QdKa QJ QaM QdPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QQ QN Qbx Qbn QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QQ QJ QcV QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork QdA Qbx Qsy Qa2 Qem.
Import Qfl Qew.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdA QcV Qa04 Qk7.
Definition Ylh6 f:=if bool_decide(f=strlit "ceil_log2")then Some(YnH(Yh guestFn_ceil_log2)64)else YaI(YvT Yaih(strlit "max"))f.
Definition Ylh7(g:exp 64)(b:prog 64):option N:=Some(34000000000000).
Definition tree_price:N:=82068190993137.
Lemma Ylh8:normal_quote_using Ylh7 Ylh6 merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylh9 {F}:@Ydq F Ylh6.
Proof.
intros f args p sh n L;unfold Ylh6;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros[= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP Yi(strlit "ceil_log2"))=Some(Yh guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as<-.
refine(YajY _ _ _ _ _ L _ _).
+vm_compute in L;injection L as<- _<-;reflexivity.
+intros vs body ls rt E;apply Ya4T;exact(Ya3M _ _ Ya36 vs _ _ _ E).
- exact(YLU _ _ Yaii _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations Ylh7 F merkle.
Proof.
repeat split;intros extra[= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _(YajX Ya3S Ykcq ltac:(vm_compute;reflexivity) (Ya4T _ _ Ykcr)s r t k M E G W)_);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _(YajX extend_loop(Yko 32*2)ltac:(vm_compute;reflexivity) (Ya4T _ _ Ykd0)s r t k M E G W)_);vm_compute;discriminate.
Qed.
Theorem YlhA {F}:@Yb1 F YA merkle tree_price.
Proof. exact(YCj Ylh7 Ylh6 Ylh9 merkle tree_price priced_rows Ylh8). Qed.
End Qdu1.
Module Qdu2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QQ QdH QaZ QdKY Qd0 QJ QaM QaI3 QdPf QdPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qa8 QbT Qao QQ QN Qbn QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu1.
Definition YlhB(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some Qdu1.tree_price else None.
Lemma YlhC {F}:@Ydq F YlhB.
Proof.
intros f ps p sh n D;unfold YlhB;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros[= <-].
rewrite merkle_decl in D;injection D as<- <- <-;exact YlhA.
Qed.
Definition YlhD:=Eval vm_compute in match Yda YlhB YVl with Some n=>n|None=>0 end.
Print YlhD.
Lemma YlhE {F}:@Yb1 F YA YVl YlhD.
Proof. refine(YdY _ YlhC _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w(s:state 64 F)j:=exists m,m+j=16/\mapped s/\tree_state m s/\Ya s nkey w/\(m=16 ->w2n w<=offset 16).
Lemma YlhF {F} w(s:state 64 F):walk_inv w s 16 ->QbT.Ybq s YOz(YA YOz+(YA YOz+YlhD)*16).
Proof.
intros Inv r t k E Good W;refine(Yos YA outer_guard YVl(walk_inv w)YlhD _ 16 s r t Inv E Good k W).
intros x j v o u(m&Sum&M&St&N&End)G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia)St N)in G.
destruct(N.ltb_spec(offset m)(w2n w))as[More|Done];[|injection G as<-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(YlhE(dec_clock x)_ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(YfU YVl ltac:(vm_compute;reflexivity)_ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w(dec_clock x)u M L St N More Step)as(T&H&B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(YI _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End Qdu2.
Module Qdu3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QQ QdH QaZ QdKY QJ QaM Qa06 QdPf QdPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QbT Qao QQ QN Qbn QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QxV Qdu2 Qu6.
Definition YlhG:=YA YOz+(YA YOz+YlhD)*16.
Definition YlhH:=segment_base Ya4D+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work Yktg(1+(YlhG+YlhH)).
Lemma YlhI {F}:@Yb1 F YA Yktg tail_fee.
Proof.
intros s r t k M E G W;refine(YWZ Yktg s(1+(YlhG+YlhH))_ r t k E G W).
rewrite(proj2 progressive_shape).
intros a[= <-]b[= <-]c[= <-].
set(u:=set_var szname(ValWord(n2w 1))(set_var off(ValWord(n2w 0))(set_var kname(ValWord(n2w 0))s))).
change(QbT.Ybq u(Seq YOz Ya4D) (1+(YlhG+YlhH))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ apply Yxw.
- apply(YlhF w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(Yktf w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))z Run)as(i&Le&Ki).
pose proof(YI _ _ _ _ Run Mu)as Mz.
pose proof(finish_known z i Mz Ki Le)as Bound.
pose proof(YajW Ya4D z j ltac:(vm_compute;reflexivity) (proj1 Mz)Work)as Cost.
unfold YlhH;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply Yxw;change YOz with(While outer_guard YVl).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite YaO in Work;cbn[work_layer]in Work;unfold QaP.Yam in Work;rewrite Bad in Work;injection Work as<-;unfold YlhG;apply N.le_add_r.
Qed.
End Qdu3.
Module Qdu4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QaZ QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QN Qbx Qbn QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork QdA Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdA Qdu3 Qa6n.
Fixpoint prefix_fee(p:prog 64):N:=match p with|DecCall _ _ f _ q=>YA p+(match YaI Yaih f with Some n=>n|None=>0 end+prefix_fee q) |_=>tail_fee end.
Lemma YlhJ {F} key sh f args q n:YaI Yaih f=Some n -> @Yb1 F YA q(prefix_fee q) -> @Yb1 F YA(DecCall key sh f args q) (prefix_fee(DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn[prefix_fee];rewrite P.
refine(Yb5f _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt(vs&A&L&Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[p sr]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros x y j;apply(Yaii _ _ _ _ _ D P);exact M.
Qed.
Definition YlhK:=Eval vm_compute in prefix_fee progressive.
Print YlhK.
Lemma YlhL {F}:@Yb1 F YA progressive YlhK.
Proof.
assert(Q:prefix_fee progressive=YlhK)by(vm_compute;reflexivity);rewrite<- Q.
do 3(eapply YlhJ;[vm_compute;reflexivity|]).
exact YlhI.
Qed.
End Qdu4.
Module Qdu5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QaZ QdKY QJ QaM Qa06 QdPg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork QdA Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdA Qk7 Qdu1 QxO Qdu4 Qpk.
Definition roots:=Yaih|+ (strlit "merkleize",Qdu1.tree_price) |+ (strlit "merkleize_progressive",YlhK).
Lemma YlJy {F}:@Ydq F(YaI roots).
Proof.
exact(YlX _ _ _ _ _ _(YlX _ _ _ _ _ _ Yaii merkle_decl YlhA)progressive_decl YlhL).
Qed.
Definition YlhM:=map strlit["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left YvT YlhM roots.
Definition Yd4C {F}:@Ydq F(YaI leaves):=YaiN YvT(fun m=>@Ydq F(YaI m))YlhM(fun a b H _=>YLU a b H)YlhM roots(fun b H=>H)YlJy.
Eval vm_compute in List.map(YaI leaves)YlhM.
End Qdu5.
Module Qdu6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ Qfj QdH QaZ QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QbT Qao QQ QN Qbn QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition scan_address:=slot(Var Local Yktz)i_key 32.
Definition YlhN g b n:=YA(While g b)+(YA(While g b)+n)*Yko 32.
Lemma YlhO {F} g b n(K:state 64 F->Prop): (forall s,K s->K(dec_clock s)) ->no_loop_control b=true -> (forall s,mapped s->K s->QbT.Ybq s b n) ->moves scan_address 32 K b ->forall s,mapped s->K s->QbT.Ybq s(While g b) (YlhN g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold YlhN;refine(N.le_trans _ _ _(Yos YA g b(fun x j=>mapped x/\K x/\ j=1+YkcW scan_address 32 x)n _ _ s r t(conj M(conj Inv eq_refl))E Good k W)_).
- intros x j w z y(Mx&J& ->)G V L Step NT;split.
+intros i A;exact(Cost(dec_clock x)Mx(Tick _ J)z y i Step NT A).
+destruct z as[z|].
*destruct z;try lia;exfalso;exact(Ya41 b Plain _ _ Step).
*destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy&a&A&In&A').
change(YkcV scan_address x=Some a)in A.
exists(1+YkcW scan_address 32 y);split.
-- unfold YkcW;rewrite A,A';apply N.add_lt_mono_l;apply YkcU;[lia|exact In].
-- exact(conj(YI _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,YkcX;lia.
Qed.
End Qdu6.
Module Qdu7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Import QdZy Qda1 Qda2.
Import Qda3 Qda7 QnR.
Local Transparent Yi guestAst.
Lemma YlhP:Yky(strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (Yh guestFn_pack_bytes) (Comb[One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition packed(vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=YkQE vs<=96/\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct[ValWord p;ValWord c])w k.
Definition pack_table:specs:=[(strlit "alloc",Ye4 100);(strlit "memcpy",YlDd);(strlit "memzero",YlDd)].
Lemma YlhQ F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(YKj F).
- exact(YlDe F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQI F)).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply specs_nil.
Qed.
Lemma YlhR(n:word 64) (c:word 64):w2n n<=96 ->wordLang.word_sh ast.Lsr(n+n2w 31)%w(w2n(n2w 5:word 64))=Some c ->w2n c<=3/\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr(n+n2w 31)%w 5)=Some c)in E;injection E as<-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma YlhS F:@spec_ok F(strlit "pack_bytes")packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(YlhQ F)YlhP eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,YlDd;cbn[Yh body].
lwalk;try solve[apply X;unfold after in*;lia].
- change(w2n n<=4096);lia.
- exact(proj2(YlhR n w0 Few Sh)).
- apply R;[unfold after in*;lia|exact(proj1(YlhR n w0 Few Sh))].
Qed.
End Qdu7.
Module Qdu8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw Qda2.
Import QdTr QeC QdJl QdPf.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma YlhT F:row_fine F log_row.
Proof.
refine(YkX4 F(strlit "ceil_log2") [(0,8)]200(0,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(0,8)(w2n n))in B;apply YkX9 in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End Qdu8.
Module Qdu9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE Qbx Qa5T QeC Q7h Qhc QdJk QdJl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKI YaI length_state.
Import Qdu5 Qdu8.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply Yd4C|constructor;[apply YlhT|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply YkX3.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End Qdu9.
Module QduA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Import QdZy Qda1 Qda2.
Import Qda3 Qda7 QnR.
Import QdJl QeC Qdu7 Qdu9.
Local Transparent Yi guestAst.
Lemma vector_decl:Yky(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ye4 100);(strlit "heap_release",Ye4 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDd);(strlit "memzero",YlDd)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YhxL F).
- exact(YhxM F).
- exact(YlhS F).
- exact(small_good F).
- exact(YlDe F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQI F)).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkX4 F(strlit "htr_bytes_vector") [top;(0,96);top]2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkX9 in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDd;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qa8 Qbx Qdu5 Qhc Qdu8.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydq F(YaI fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(leaves,vector_row::snd tree_state)_)).
split;[apply Yd4C|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaI fast_leaves)YlhM.
End QduA.
Module QduB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QN Qbx Qbn QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu6 QduA.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YlhN g b)(Yda(YaI fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YVQ ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb1 F YA(While g(counted_call f args i_key)) (YA(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Yda _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YlhO g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(YdY _ fast_sound _ _ Q a x y i Ma).
- apply(Ykca YVQ f args i_key(Var Local Yktz)32 j);[exact YkcT|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykcb _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaI fast_leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QduB.
Module QduC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QcQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QbT Qao QQ QN Qbn QcQ QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QxV.
Definition rb:=dispatch YWf YZk.
Definition rg:=Yku3 request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YGD w->List.forallb(differs w)YZk=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/ (exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YGD)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Yku9 YWf w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybj _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YZk dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\ (forall i,Ya s i_key i ->dimword 64-YeS i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->QbT.Ybq s request_loop(YA request_loop+(YA request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Yos YA rg rb no_kind_inv 1000 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0T a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(YeS i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(YajW rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YO9 i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(YajW rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QduC.
Module QduD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu5.
Definition rb:=dispatch YWf YZk.
Definition rg:=Yku3 request_loop.
Definition YlhU:N:=Eval vm_compute in match Yda(YaI leaves)rb with Some n=>n|None=>0 end.
Print YlhU.
End QduD.
Module QduE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QN Qbx Qbn QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu5 Qdu6.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YlhN g b)(Yda(YaI leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YVQ ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb1 F YA(While g(counted_call f args i_key)) (YA(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Yda _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YlhO g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(YdY _ Yd4C _ _ Q a x y i Ma).
- apply(Ykca YVQ f args i_key(Var Local Yktz)32 j);[exact YkcT|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykcb _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaI leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QduE.
Module QduF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QcV QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QcV Qdu5 QduE.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match Yda(YaI(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition request_fee:=YnH requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End QduF.
Module QduG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QQ QaN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qa8 Qao QQ QN Qbx QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu5 QbM QduD.
Definition YlhV(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma YlhW {F} args w c g fs(s:state 64 F)j:Ya s YGD w ->bool_decide(w=n2w c)=false ->source_work YA(dispatch args fs)s=Some j ->exists k,source_work YA(dispatch args((c,g)::fs))s=Some k/\ k<=10+j.
Proof.
intros K D W;cbn[dispatch];rewrite YaO;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite<-YaO,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma YlhX {F} args w fs(s:state 64 F):Ya s YGD w ->List.forallb(differs w)fs=true ->exists k,source_work YA(dispatch args fs)s=Some k/\ k<=YlhV fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite YaO;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(YlhW args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold YlhV in*;cbn[List.length];lia].
Qed.
Lemma YlhY {F} args w f fs(s:state 64 F)j:Ya s YGD w ->pick w fs=Some f ->source_work YA(Call(Some(None,None))f args)s=Some j ->exists k,source_work YA(dispatch args fs)s=Some k/\ k<=YlhV fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(YlhW args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold YlhV in*;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite YaO;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite YaO in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=YlhV((c,f)::fs)+10+j);lia].
- assert(Kt:Ya t YGD w)by(unfold Ya;rewrite(Ybg YGD(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K).
destruct(YlhX args w fs t Kt R)as(k&T&L);rewrite<-YaO,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=YlhV((c,f)::fs)+10+j);unfold YlhV in*;cbn[List.length];lia].
Qed.
Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YWf.
Definition selected_price f:=Yda(YaI leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YZk=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YGD w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YA rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Yda _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(Yaz YA(selected_call f)s)as(j&J).
destruct(YlhY YWf w f YZk s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkuA YWf w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(YdY _ Yd4C _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End QduG.
Module QduH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QQ QaN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qa8 QbT Qao QQ QN Qbx Qbn QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qpk Qdu5 Qdu6 QduC QduD QduF QduG QduA.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YWf.
Definition selected_price f:=Yda(YaI fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YZk=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YGD w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YA rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Yda _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(Yaz YA(selected_call f)s)as(j&J).
destruct(YlhY YWf w f YZk s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkuA YWf w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(YdY _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YZk=Some f ->List.In(f,1%nat)YVQ -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YGD w->QbT.Ybq s request_loop(YlhN rg rb single_fee).
Proof.
intros P In Bound;refine(YlhO rg rb single_fee(fun u:state 64 F=>Ya u YGD w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkuA YWf w f _ a Ka P)in E.
refine(Ykca YVQ f YWf i_key(Var Local Yktz)32 1(fun u=>Ya u YGD w)YkcT In(proj2 QdPh.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybg YGD(counted_call f YWf i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykcb _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=YlhN rg rb single_fee.
Lemma request_loop_work {F}:@Yb1 F YA request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YGD w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YZk in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykts _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yktt _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Yktu _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Yktv _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Yktw _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaI leaves)YkuB with Some n=>n|None=>0 end.
Lemma list_work {F}:@Yb1 F YA YkuB list_fee.
Proof.
refine(YCj(fun _ _=>Some dispatch_loop_cost)_ Yd4C _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match Yda(YaI request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Yb1 F YA requests total_requests.
Proof. refine(YdY _(YlX _ _ _ _ _ _ Yd4C YkuH list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QduH.
Module QduI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu5 QduB QduH.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",QduB.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match Yda(YaI(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition YlhZ:=Eval vm_compute in merkle_cost total_requests.
Print YlhZ.
End QduI.
Module QduJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QaA QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qad Qcg QdJv.
Import QeC.
  Definition heaped(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\YkYu w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>G vs/\YkYu w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->YkYu w' ->space w'<=space w ->kr v w' k.
Lemma Ylha F f ps body sh G n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(heaped G n P) ->@spec_ok F f(held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh(Gv&Hw&Hx&Hr)r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs(fun k=>k<=n) (fun v _ k=>k<=n/\P vs v)M W L Sh(conj Gv(conj Hw(conj(fun _ h=>h) (fun v _ k a b=>conj a b))))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le&Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as<- <- <-.
destruct(YdS body s t _ Fl M(proj2(YkYw s w W)Hw)E eq_refl)as(Rm&Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(YkYw t _ W')Ht)|rewrite<-(YkYv t _ W'),<-(YkYv s w W);exact Rm].
Qed.
  Definition Ylhb:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=> (forall k,k<=100 ->kx k) /\YkYu w/\forall v w' k,k<=100 ->YkYu w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma Ylhc F:@spec_ok F(strlit "alloc")Ylhb.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[Ylhb]in H;try contradiction;destruct H as(Hx&Hw&Hr).
pose proof(YKj F ps body sh D s w _(fun k=>k<=100)(fun _ _ k=>k<=100)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as C.
pose proof(YkZ1 F ps body sh D s w[ValWord n] (fun _=>True)(fun _ w' _=>YkYu w' /\space w'+w2n n<=space w)M W L Sh(conj(fun _=>Logic.I)(conj Hw(fun _ _ _ a b=>conj a b)))r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1&_&C),T as(w' &W' &T1&T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma Ylhd w:space w<=2952790018.
Proof.
assert(Lim:w2n Yy=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
  Lemma Ylhe:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylhf:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylhg:N:=28.
Definition modest(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word n)]=>w2n n<=2^Ylhg|_=>False end.
Definition log_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Ylhg/\w2n n<=2^w2n d|_,_=>False end.
Lemma Ylhh(d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl(n2w 1)d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by exact Ld;change(w2n(n2w 1:word 64))with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem Ylhi F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylhe eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Ylhg in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Ye2(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w1 a(d& -> &Ld&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Ylhh(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply Ytt in G1;cbn[word_cmp]in G1;rewrite YpD in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+apply YyW in G1;cbn[word_cmp]in G1;rewrite YpD in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,Ylhg;split;assumption].
Qed.
Definition one_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs with[a;b]=>v=a \/v=b|_=>False end.
Theorem Ylhj F:@spec_ok F(strlit "max") (heaped(fun _=>True)100 one_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylhf eq_refl);intros vs w kx kr Sh(_&Hw&Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma Ylhk F:@spec_ok F(strlit "heap_mark") (heaped(fun _=>True)100(fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&_&Hx&Hr);exact(YhxL F ps body sh D s w vs kx kr M W L Sh(conj Hx(fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP Yi(strlit "heap_mark")=Some(ps,(Yh guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem Ylhl F:@spec_ok F(strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhe ltac:(vm_compute;reflexivity) (Ylhi F)). Qed.
Theorem Ylhm F:@spec_ok F(strlit "max") (held(fun _=>True)100 one_of).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhf ltac:(vm_compute;reflexivity) (Ylhj F)). Qed.
Theorem Ylhn F:@spec_ok F(strlit "heap_mark") (held(fun _=>True)100(fun _ _=>True)).
Proof. destruct mark_lookup as(ps&sh&D);exact(Ylha F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (Ylhk F)). Qed.
End QduJ.
Module QduK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QdKa QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ Qay QbM QT QN Qj4 Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ.
  Definition Ylho:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->YaI QduA.fast_leaves f=Some n ->@spec_ok F f(Ye4 n).
Proof. intros D Q;exact(Yt8 F _ _ _ _ _ D(QduA.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition Ylhp:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True)); (strlit "alloc",Ylhb);(strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "sha256_pair",Ye4 Ylho);(strlit "heap_release",Ye4 5)].
Lemma pair_flat F:@spec_ok F(strlit "sha256_pair") (Ye4 Ylho).
Proof. flat. Qed.
Lemma Ylhq F:@spec_ok F(strlit "heap_release") (Ye4 5).
Proof. flat. Qed.
Lemma Ylhr F:@specs_ok F Ylhp.
Proof.
unfold Ylhp;repeat(apply specs_cons;[|]);[exact(Ylhl F)|exact(Ylhm F)|exact(Ylhn F)|exact(Ylhc F)|exact(YkQI F)|exact(YkQJ F)|exact(pair_flat F)|exact(Ylhq F)|exact specs_nil].
Qed.
Lemma Ylhs:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylht(vs:list(panSem.v 64)):Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28/\w2n l<=2^28|_=>False end.
Definition Ylhu:N:=1360000000000.
  Lemma Ylhv(a:word 64):w2n a<=2^28 ->w2n(a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma Ylhw(c:word 64)r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb(negb(bool_decide(1=0)))false)with false in H;injection H as<-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small(a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in*;rewrite<-(n2w_w2n a),<-(n2w_w2n b)at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma Ylhx b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with|- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t|- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition Ylhy:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price[a;b;panSem.Val(Word(n2w 32))]=Ylhy.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with|- QA0.fits[_;_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end;rewrite ?short_price in*;unfold Ylhy in*.
  Lemma Ylhz(n d s:word 64)a b:log_of[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln)Sh Sp;unfold Ylhg in Ld;pose proof(Ylhh(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite Ylhv in Sp by exact Up;pose proof(Ylhd b);pose proof(Ylhd a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply Ylhv;change(2^28)with 268435456;lia.
- rewrite Ylhv;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(Ylhz n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Vn& ?Vr)end.
Lemma copy_most a b(x:word 64):w2n x<=2952790016 ->copy_price[a;b;panSem.Val(Word x)]<=35433480902.
Proof. intro H;exact(Ylhx 38 96(w2n x)2952790016 H). Qed.
Lemma Yli0 a(x:word 64):w2n x<=2952790016 ->Y1k[a;panSem.Val(Word x)]<=23991419371.
Proof. intro H;exact(Ylhx 36 65(w2n x)2952790016 H). Qed.
Ltac bulk:=repeat match goal with|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(copy_most a b x ltac:(lia)));clear H|H:?k<=Y1k[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(Yli0 a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,Ylhb,guarded,priced,Ye4.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem Yli1 F:@spec_ok F(strlit "merkleize") (heaped Ylht Ylhu(fun _ _=>True)).
Proof.
apply(body_ok F Ylhp 40 _ _ _ _ _(Ylhr F)Ylhs eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn&Gl).
unfold guestFn_merkleize;open_step;unfold Ylhp;twalk;try solve[apply Hx;unfold after,Ylhu in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,Ylhu in*;lia].
all:try solve[apply Hr;[unfold after,Ylhu in*;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold QA0.fits,YkQE;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,Ylhu in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,Ylhu;lia|split;intro Gc].
- apply Ytt in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,Ylhu in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(Ylhw _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Ye2(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Ylhu;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,Ylhu in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+apply YyW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,Ylhu in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,Ylhu in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=1351272000100+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Ylhu;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,Ylhu in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,Ylhu in*;lia].
all:apply Hr;[unfold after,Ylhu in*;lia|exact Logic.I].
Qed.
Theorem Yli2 F:@spec_ok F(strlit "merkleize") (held Ylht Ylhu(fun _ _=>True)).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhs ltac:(vm_compute;reflexivity) (Yli1 F)). Qed.
End QduK.
Module QduL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QaZ QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QduH QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ QduK.
  Definition few:N:=92274688.
Definition Yli3(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylhb);(strlit "merkleize",held Ylht Ylhu(fun _ _=>True)); (strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "sha256_pair",Ye4 Ylho);(strlit "heap_release",Ye4 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(Ylhc F)|exact(Yli2 F)|exact(YkQI F)|exact(YkQJ F)|exact(pair_flat F)|exact(Ylhq F)|exact specs_nil].
Qed.
Lemma Yli4:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition progress_fee:N:=20410000000000.
Lemma Yli5(c:word 64)r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma Yli6 a:Y1k[a;panSem.Val(Word(n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?Yli6 in*;try match goal with|- QA0.fits[_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end.
  Definition rounds_at(base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkYu w/\a<=h+(Ylhu+300)*k.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive") (heaped Yli3 progress_fee(fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)Yli4 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold Yli3,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye2(rounds_at base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,Ylhu;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ak);reduce;split;[apply Hx;unfold after,Ylhu,progress_fee in*;lia|split;intro Gc].
- apply Ytt in Gc;cbn[word_cmp]in Gc;rewrite YpD in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold Ylht,Ylhu in*;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(Yli5 _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YMP by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,Ylhu;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold Ylhu in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Ye2(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=20400000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply Ytt in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
  Lemma Yli7 F:@spec_ok F(strlit "mix_in_length") (Ye4 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped Yli3 progress_fee(fun _ _=>True));(strlit "mix_in_length",Ye4 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(Yli7 F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks") (heaped Yli3 list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold Yli3 in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
  Definition Yli8(_:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma copy_flat F:@spec_ok F(strlit "memcpy") (Ye4 3825909825638).
Proof. flat. Qed.
Lemma clear_flat F:@spec_ok F(strlit "memzero") (Ye4 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",Ylhb);(strlit "memcpy",Ye4 3825909825638);(strlit "memzero",Ye4 2590459777786)].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylhc F)|exact(copy_flat F)|exact(clear_flat F)|exact specs_nil]. Qed.
Lemma Yli9:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition pack_fee:N:=6416369604000.
Lemma chunk_count(c:word 64)r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n(r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
pose proof(Ylhd b);pose proof(Ylhd a);unfold few.
set(r:=word_lsr c 5)in*;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(Yi8 c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod(w2n c)32 ltac:(discriminate))as Dm.
assert(E:w2n(r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)pack_fee Yli8).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)Yli9 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold Yli8,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)pack_fee Yli8).
Proof. exact(Ylha F _ _ _ _ _ _ _ Yli9 ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
  Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)pack_fee Yli8); (strlit "htr_plist_chunks",heaped Yli3 list_fee(fun _ _=>True));(strlit "heap_release",Ye4 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(pack_held F)|exact(list_heaped F)|exact(Ylhq F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=29416829397000.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)bytes_fee(fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia].
all:first[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]|idtac].
all:match goal with H:Yli8 _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End QduL.
Module QduM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QbT Qao QQ QN QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qdu6.
Import QbT QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QdJv QduB QeC QduJ QduK QduL.
    Definition soft(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(YkYu w ->YkYu w') ->kr v w' k.
Lemma YliA F f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(Ye4 n) ->@spec_ok F f(soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh(Hx&Hr)r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs(fun k=>k<=n)(fun _ _ k=>k<=n)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as<- <- <-;intro Hw.
exact(proj1(YkYw t _ W')(proj2(YdS body s t _ Fl M(proj2(YkYw s w W)Hw)E eq_refl))).
Qed.
Ltac soften:=eapply YliA;[vm_compute;reflexivity|vm_compute;reflexivity|flat].
  Definition YliB:prog 64:=site Yku1 payload.
Definition YliC:prog 64:=site Yku2 payload.
Definition loop_part(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition round_fee:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)bytes_fee(fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F(s:state 64 F):mapped s ->has_heap s ->QbT.Ybq s(loop_part YliB)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(round_table_ok F)M(Yhsa s)_).
intros w W;pose proof(proj1(YkYw s w W)H)as Hw.
let v:=eval vm_compute in(loop_part YliB)in change(loop_part YliB)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in*;unfold after in*;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in YlhN(Yku3 YliB) (loop_part YliB)round_fee.
Lemma YliD F(s:state 64 F):mapped s ->has_heap s ->QbT.Ybq s YliB tx_fee.
Proof.
intros M H;destruct Yku5 as(L1&A1&_).
assert(Sh:YliB=While(Yku3 YliB) (loop_part YliB))by(vm_compute;reflexivity).
assert(Bd:loop_part YliB=counted_call(strlit "htr_pbytes") (Yku4 YliB)i_key)by(vm_compute;reflexivity).
change tx_fee with(YlhN(Yku3 YliB) (loop_part YliB)round_fee).
rewrite Sh at 1;refine(YlhO _ _ round_fee has_heap(fun _ h=>h)_(fun u Mu Hu=>round_priced F u Mu Hu)_ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(Ykca YVQ(strlit "htr_pbytes")_ i_key(Var Local Yktz)32 2);[exact YkcT|exact Yktq|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+rewrite<-Bd in Run;exact(proj2(YdS(loop_part YliB)a z None ltac:(vm_compute;reflexivity)Ma Ha Run eq_refl)).
+refine(Ykcb _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee(Yku3 YliC) (loop_part YliC)with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in YA YliC+wd_extra.
Print tx_fee. Print wd_fee.
End QduM.
Module QduN.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa97 QG.
Local Opaque Yi evaluate Yh.
Import Qcz Qcg.
Import panProps.
Import Qac QdH.
Open Scope N_scope.
Import Qdu0 Qdtz QduM QaIw QaIz QU Qdo Qbn Qao QaP.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s(Yc8f "ntx")=Some(ValWord w)->w<>n2w 0 ->evaluate(Yc8j Transactions,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc8l s _ j n w Le Cap Is Ns G V)|].
pose proof(YhI(strlit "i")(Yc8j Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhI(strlit "ntx")(Yc8j Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma YckA {F} (head s:state 64 F)n:mapped head ->n<=2^32 ->count n head ->reached YNA head YNA s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yc8f "ntx"). set(b:=Yc8j Transactions).
change(reached(While g b)head YNA s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ns&j&Le&Is)|Ex];[|right;exact(Yy5 _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition funded {F} (start:state 64 F):=exists head n,reached QG.entry_call start Yc8y head/\count n head/\ n<=7864320.
Definition fee:=YA YNA+(YA YNA+round_fee)*7864320.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->funded start ->YbZ QG.entry_call start YNA fee.
Proof.
intros M Base(head&n&Site&Init&Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(YckA head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylh5 _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc8f "ntx"). set(b:=Yc8j Transactions).
unfold fee;eapply N.le_trans.
- refine(Yos YA g b(fun x l=>reached QG.entry_call start YNA x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (Ylh3 start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start YNA y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
exists(n-(i+1));split;[lia|split].
- change YNA with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8l x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QduN.
Module QduO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QcQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QbT Qao QQ QN Qbn QcQ QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QxV.
Definition rb:=dispatch YWf YZk.
Definition rg:=Yku3 request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YGD w->List.forallb(differs w)YZk=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/ (exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YGD)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Yku9 YWf w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybj _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YZk dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\ (forall i,Ya s i_key i ->dimword 64-YeS i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->QbT.Ybq s request_loop(YA request_loop+(YA request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Yos YA rg rb no_kind_inv 118 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0T a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(YeS i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(YajW rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YO9 i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(YajW rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QduO.
Module QduP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw Qda2.
Import QdTr QeC QdJl QdPf.
Definition YliE lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma YliF F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->row_fine F(YliE lo d).
Proof.
intros Low High D.
refine(YkX4 F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply YkX9 in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Ytt in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- assert(Gd:d<=i).
{ apply YyW in G;cbn[word_cmp]in G;rewrite YpD in G;apply N.ltb_ge in G.
assert(C:i=0 \/i=1 \/i=2 \/i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as<-; [change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QduP.
Module QduQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QbA QT QN QQ Qbn Qds Qg3 QrN.
Import QdJS QrN Q8A QaN Qbx Qa8 Qpk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
  Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n/\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if Ydc x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if Ydc x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.
Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with|asm.Equal=>equal_of a b|asm.NotEqual=>option_map negb(equal_of a b) |asm.Lower=>lower_of a b|asm.NotLower=>option_map negb(lower_of a b) |asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None|_=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c) |Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255) |Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y)) |Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x) |panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top|_=>top end.
  Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with|asm.Equal=>cut_equal t a b|asm.NotEqual=>cut_equal(negb t)a b|asm.Lower=>cut_lower t a b|asm.NotLower=>cut_lower(negb t)a b|asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b) |asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b) |_=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
  Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l else learn a x(learn b y l) |_=>l end.
  Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Yi8 w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Yi8 w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with|- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b) | |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Yi8 w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Yi8 w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if Ydc x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(Ydc x y);reflexivity|].
destruct(Yc8 x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(Yc8 z y)as[->|E];[reflexivity|destruct(Yc8 y z);congruence].
- rewrite IH;destruct(Yc8 y z)as[->|E];[destruct(Yc8 x z);congruence|reflexivity].
Qed.
Lemma lower_of_sound a b x y t:lower_of a b=Some t ->fst a<=x<=snd a ->fst b<=y<=snd b ->(x<?y)=t.
Proof.
unfold lower_of;intros H A B;destruct(N.ltb_spec(snd a) (fst b));[injection H as<-;apply N.ltb_lt;lia|].
destruct(N.leb_spec(snd b) (fst a));[injection H as<-;apply N.ltb_ge;lia|discriminate H].
Qed.
Lemma equal_of_sound a b(x y:word 64)t:equal_of a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->bool_decide(x=y)=t.
Proof.
unfold equal_of;intros H A B;destruct(andb _ _)eqn:E.
- injection H as<-;apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3];apply N.eqb_eq in E1,E2,E3.
apply bool_decide_spec;rewrite<-(n2w_w2n x),<-(n2w_w2n y);f_equal;lia.
- destruct(orb _ _)eqn:O;[injection H as<-|discriminate H];destruct(bool_decide(x=y))eqn:Q;[|reflexivity].
apply bool_decide_spec in Q;subst y;apply orb_true_iff in O as[O|O];apply N.ltb_lt in O;lia.
Qed.
Lemma less_small(x y:word 64):w2n x<half ->w2n y<half ->word_lt x y=(w2n x<?w2n y).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n x));[lia|];destruct(N.leb_spec half(w2n y));[lia|].
destruct(N.ltb_spec(w2n x) (w2n y));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma decide_sound c a b(x y:word 64)t:decide_cmp c a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->word_cmp c x y=t.
Proof.
intros H A B;destruct c;cbn[decide_cmp]in H;cbn[word_cmp];try discriminate H.
- exact(equal_of_sound a b x y t H A B).
- rewrite YpD;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite YpD;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as ->by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YpD;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YpD;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YkSu;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YkSu;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
apply N.min_glb;[apply L|];eapply N.le_trans;[apply R|apply L].
Qed.
Section States.
Context {F:Type}.
Definition knows(s:state 64 F) (l:renv):=forall x a u,rassoc x l=Some a ->FLOOKUP(locals s)x=Some u ->ranged a u.
Lemma lor_below x y k:x<2^k ->y<2^k ->N.lor x y<2^k.
Proof.
intros X Y;assert(H:N.lor x y=N.lor x y mod 2^k).
{ apply N.bits_inj;intro n;destruct(N.ltb_spec n k)as[L|L];[rewrite N.mod_pow2_bits_low by exact L;reflexivity|rewrite N.mod_pow2_bits_high by exact L].
rewrite N.lor_spec,<-(N.mod_small x(2^k)X),<-(N.mod_small y(2^k)Y),!N.mod_pow2_bits_high by exact L;reflexivity. }
rewrite H;apply N.mod_lt,N.pow_nonzero;lia.
Qed.
Lemma lsl_value(x:word 64)k:k<64 ->w2n(word_lsl x k)=(w2n x*2^k)mod wrap.
Proof.
intros L;unfold word_lsl;destruct(N.ltb_spec(dimindex 64-1)k)as[G|_];[change(63<k)in G;lia|].
rewrite w2n_n2w;reflexivity.
Qed.
Lemma or_below(x y:word 64)a b:w2n x<=a ->w2n y<=b ->w2n(word_or x(word_or y(n2w 0)))<=2^N.max(N.size a) (N.size b)-1.
Proof.
intros A B;assert(Z:w2n(word_or y(n2w 0:word 64))=w2n y).
{ unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity. }
unfold word_or at 1;rewrite Z,w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
assert(H:N.lor(w2n x) (w2n y)<2^N.max(N.size a) (N.size b)).
{ apply lor_below;eapply N.le_lt_trans.
1:exact A. 2:exact B. all:eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]. }
lia.
Qed.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkNt b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E; (destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^fst q<=2^w2n y)by(apply N.pow_le_mono_r;lia).
assert(fst p*2^fst q<=w2n x*2^w2n y)by(apply N.mul_le_mono;lia).
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_set(s:state 64 F)l x a v:knows s l ->ranged a v ->knows(set_var x v s) (setr x a l).
Proof.
intros K A y b u;unfold setr;cbn[rassoc set_var set_locals locals];rewrite FLOOKUP_UPDATE,rassoc_drop.
destruct(Yc8 y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(Yc8 x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(Yc8 y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as<-;exact A|].
destruct(Yc8 x y);[congruence|exact(K y b u)].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as<-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in*.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in*;set(d:=w2n y/z)in*.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma below_half_sound a(x:word 64):inside a(w2n x) ->w2n x<half ->inside(below_half a) (w2n x).
Proof.
unfold below_half;intros A B;unfold inside in A;destruct a as[a0 a1];cbn[fst snd]in*;cases_of;cbn[fst snd];apply inside_of;cbn[fst snd];lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as<-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Yi8 x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a/\rassoc x m=Some b/\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(Yc8 x y)as[->|D].
- intros[= <-];exists a,b;auto.
- exact IH.
- intro H;destruct(IH H)as(? & ? &_&Q&_);congruence.
- exact IH.
Qed.
Lemma knows_left s l m:knows s l ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&A&_& ->);apply join_left;exact(K x a u A E). Qed.
Lemma knows_right s l m:knows s m ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&_&B& ->);apply join_right;exact(K x b u B E). Qed.
Lemma knows_leave(t:state 64 F)l x old:knows t l ->knows(set_locals(res_var(locals t) (x,old))t) (rdrop x l).
Proof.
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(Yc8 x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.
  Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with|- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true|a::r,p::q=>andb(fit a p) (fits r q) |_,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None| (g,(pats,out))::r=>if andb(Ydc f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
  Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YA p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l)) |Seq a b=>match price a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else match price a(refine e true l),price b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end|_=>None end.
  Section Sound.
Variable F:Type.
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YA body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Yb1 F YA(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o/\match r with|None=>exists l,rn o=Some l/\knows t l|Some panSem.Break=>exists l,rb o=Some l/\knows t l|Some(panSem.Return v)=>exists a,rr o=Some a/\ranged a v|Some panSem.Continue=>False|_=>True end.
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(Yc8 x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:Yix n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as<-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l&E&K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as<-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YA(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YA(While e q))in*.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-YaO in W;destruct(Yaz YA q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YI _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(Yaz YA(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Ykh]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YA(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QMo.YaIM _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybg x(While e p)Fr s t None E Logic.I). }
all:rewrite YaO in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YA(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-YaO in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(Yaz YA p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]); (destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YA(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YA(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(Yaz YA p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YA(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?YaO,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km); (destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr]; [first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?YaO,J in W;destruct(Yaz YA q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YI _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YA(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-YaO in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(Yaz YA q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(Yaz YA p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold YgK in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YA(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]); (eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold YgK in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YA(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(Yaz YA p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YI _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.
  Definition known(m:YoP) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r|None=>match YaI m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:YoP)e q:=Yda(YaI m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
  Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(Ydc x)r)) (distinct r)end.
  Definition sink T n(m:YoP)f:YoP:=match FLOOKUP Yi f with None=>m|Some(ps,(p,_))=>match body_price m T n p[]with None=>m|Some o=>match YaI m f with Some old=>if rc o<?old then m|+ (f,rc o)else m|None=>m|+ (f,rc o)end end end.
Section Tables.
Variable F:Type.
Definition row_fine(a:row):=row_ok F(fst a) (fst(snd a)) (snd(snd a)).
Lemma fit_sound a p(c:word 64):fit a p=true ->inside a(w2n c) ->inside p(w2n c).
Proof.
unfold fit;intros H A;apply orb_true_iff in H as[H|H].
- apply andb_true_iff in H as[H0 H1];apply N.leb_le in H0,H1;pose proof(flat_inside a c A);apply inside_of;lia.
- apply andb_true_iff in H as[H0 H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3];apply N.ltb_lt in H0,H1;apply N.leb_le in H2,H3.
unfold inside in*;destruct(N.leb_spec(fst a) (snd a)),(N.leb_spec(fst p) (snd p));lia.
Qed.
Lemma fits_sound args pats vs:fits args pats=true ->List.Forall2 ranged args vs ->List.Forall2 ranged pats vs.
Proof.
revert args vs;induction pats as[|p q IH];intros[|a r]vs H V;cbn[fits]in H;try discriminate H;[exact V|].
apply andb_true_iff in H as[H H2];inversion V as[|? v ? w V0 Vr];subst.
constructor;[|exact(IH r w H2 Vr)];unfold ranged in*;destruct v as[[c]|?|? ?];try exact I;exact(fit_sound a p c H V0).
Qed.
Lemma known_ok m T:@Ydq F(YaI m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(Yc8 f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaI m f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Ydq F(YaI m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(YdY _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(Ydc x)ps=false ->forall m:fmap mlstring(panSem.v 64),FLOOKUP(m|++ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(Yc8 x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY|++ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(Yc8 x p)as[->|D].
- injection A as<-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as<-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.
Lemma sink_sound T n m f:@Ydq F(YaI m) ->List.Forall row_fine T ->@Ydq F(YaI(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Ydq F(YaI(m|+ (f,rc o)))).
{ refine(YlX m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaI m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End QduQ.
Module QduR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM Qao QbA QT QN Qbn Qds Qg3 QrN.
Import QdJS QrN Q8A Qbx Qa8 Qpk QduQ Q7h.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
    Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end|Var Local x=>match b with Var Local y=>Ydc x y|_=>false end|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with|panLang.Skip=>match b with panLang.Skip=>true|_=>false end|Assign Local x e=>match b with Assign Local y f=>andb(Ydc x y) (exp_same e f)|_=>false end|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(Yc8 x y);[congruence|discriminate H].
- destruct b as[| | | | | | | | |g m| | | | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z].
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | |g m| | | | |];try discriminate H.
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);destruct f,g;reflexivity.
- destruct b as[| | | | | | | | | | |g r s| | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | | | |g r s| | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
Qed.
Lemma prog_same_eq:forall a b,prog_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind|- _=>destruct k end;try discriminate H);destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind|- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:Ydc ?x ?y=true|- _=>destruct(Yc8 x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
  Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(YoP*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a|Some o=>match YaI(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Yb1 F YA(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Ydq F(YaI(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Ydq F(YaI m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydq F(YaI(fst a|+ (strlit f,rc o)))).
{ refine(YlX(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaI(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkSw,YkSz),YkT6)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(YkT7 F)|constructor]. Qed.
End QduR.
Module QduS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE Qa8 Qbx Qa5T QeC Q7h Qhc QdJk QdJl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKI length_state.
Import Qdu5 Qdu8.
Definition economical:=leaves|+ (strlit "memzero",QdVN.zero) |+ (strlit "memcpy",QdVN.copy).
Lemma economical_ok {F}:@Ydq F(YaI economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaI in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVN.YZS F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVN.zero_bound F ps p sh Decl).
+exact(Yd4C _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply YlhT|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with(_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply YkX3.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QduS.
Module QduT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE Qa8 Qbx Qa5T QeC Q7h Qhc QdJk QdJl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKI length_state.
Import Qdu5 Qdu8.
Definition economical:=leaves|+ (strlit "memzero",QdVN.zero) |+ (strlit "memcpy",QdVN.copy).
Lemma economical_ok {F}:@Ydq F(YaI economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaI in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVN.YZS F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVN.zero_bound F ps p sh Decl).
+exact(Yd4C _ _ _ _ _ Decl Lookup).
Qed.
Import QduP QduQ QduR.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[YliE lo d;log_row]).
Lemma YliG F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(YliF F lo d A B C)|constructor;[exact(YlhT F)|constructor]]].
Qed.
Definition YliH:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) -> (let z:=buckets lo hi d in exists k,k<=YliH/\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (YliH,(0,0)).
Proof.
intros A B C(k&Le&Eq).
destruct(YliG F lo hi d A B C)as(G&T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P&Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=YliH.
Definition YliI:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma YliJ F:row_fine F YliI.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (YliH,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ranged(2,2)v \/ranged(3,4)v \/ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply YkX9 in H;[|lia].
destruct(N.le_gt_cases(w2n w)1)as[H1|H1];[left|right;destruct(N.le_gt_cases(w2n w)2)as[H2|H2];[left|right;destruct(N.le_gt_cases(w2n w)4)as[H4|H4];[left|right]]];cbn[ranged];apply inside_of;cbn[fst snd];lia. }
inversion R as[|? v ? tail H Rest];subst.
inversion Rest as[|? y ? ys H1 T];subst.
destruct(C y H1)as[Y|[Y|[Y|Y]]].
- refine(branch F 0 1 0 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 168625;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 2 2 1 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 146532;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 3 4 2 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 132935;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 5 8 3 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 119338;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
Qed.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof. apply YkX3;exact(YliJ F). Qed.
Definition tree_state:state2:=(economical,YliI::snd QduS.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply YliJ|exact(proj2(QduS.compact_good F))]]. Qed.
End QduT.
Module QduU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Import QdZy Qda1 Qda2.
Import Qda3 Qda7 QnR.
Import QdJl QeC Qdu7 QduT.
Local Transparent Yi guestAst.
Lemma vector_decl:Yky(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ye4 100);(strlit "heap_release",Ye4 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDd);(strlit "memzero",YlDd)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YhxL F).
- exact(YhxM F).
- exact(YlhS F).
- exact(small_good F).
- exact(YlDe F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQI F)).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkX4 F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkX9 in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDd;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,YliH,after in*;lia|apply R;[unfold small_price,YliH,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qa8 Qbx Qdu5 Qhc Qdu8.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydq F(YaI fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaI fast_leaves)YlhM.
End QduU.
Module QduV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QU QT QN QQ QaN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qa8 QbT Qao QQ QN Qbx QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu6 QduO QduD QduG QduU.
Definition selected_call f:prog 64:=Call(Some(None,None))f YWf.
Definition selected_price f:=Yda(YaI fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k|None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YZk=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YGD w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YA rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Yda _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(Yaz YA(selected_call f)s)as(j&J).
destruct(YlhY YWf w f YZk s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkuA YWf w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(YdY _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YZk=Some f ->List.In(f,1%nat)YVQ -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YGD w->QbT.Ybq s request_loop(YlhN rg rb single_fee).
Proof.
intros P In Bound;refine(YlhO rg rb single_fee(fun u:state 64 F=>Ya u YGD w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkuA YWf w f _ a Ka P)in E.
refine(Ykca YVQ f YWf i_key(Var Local Yktz)32 1(fun u=>Ya u YGD w)YkcT In(proj2 QdPh.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybg YGD(counted_call f YWf i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykcb _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=YlhN rg rb single_fee.
Definition YliK {F}(s:state 64 F):=exists c,c<=4/\Ya s YGD(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->YliK s->QbT.Ybq s request_loop dispatch_loop_cost.
Proof.
intros M(c&B&K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykts ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yktt ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl Yktu ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Yktv ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Yktw ltac:(vm_compute;discriminate)s M K).
Qed.
End QduV.
Module QduW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN QQ.
Open Scope N_scope.
Import QbT Qa8 QJ QU Qlw.
Import Ast.
Local Opaque Yi evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->Ybq s p n.
Lemma YliL {F} k w c a b x sh f args tail: @Ydq F c->c f=Some a->x<>k->@keyed F k w tail b-> @keyed F k w(DecCall x sh f args tail) (YA(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply QdXz.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as<- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma YliM {F} k w b x sh e tail:x<>k->@keyed F k w tail b-> @keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End QduW.
Module QduX.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM QT QN.
Open Scope N_scope.
Import Qa8 QJ QnS.
Import Ast.
Import Qbx QduV QduW QdPh QduU.
Local Opaque Yi evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaI fast_leaves)YkuB with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YGD(n2w c)YkuB list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YGD(n2w c)YkuB b->b<=list_fee->@keyed F YGD(n2w c)YkuB list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold YkuB;cbn[Yh guestFn_htr_request_list body].
eapply YliL;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply YliL;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply YliM;[discriminate|].
intros s M K;eapply YGO;[exact M| |].
+exact(request_loop_work s M(ex_intro _ c(conj C K))).
+eapply YdY;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End QduX.
Module QduY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN QQ Qbn.
Open Scope N_scope.
Import QbT QJ QU.
Import Ast.
Import QdPh Qdt1.
Local Opaque Yi evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YGD(n2w c)->Ybq s YkuB list_fee.
Import lemmas.
Definition YliN(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f(Const w::_) =>if bool_decide(f=strlit "htr_request_list")then if w2n w<=? 4 then Some(YA p+list_fee)else None else None|_=>None end.
Lemma YliO {F} p n:YliN p=Some n->@Yb1 F YA p n.
Proof.
destruct p;try discriminate;unfold YliN.
repeat match goal with|- (match ?x with _=>_ end) =_ ->_=>destruct x eqn:?;try discriminate end.
intro H;injection H as<-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true|- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _<=? 4)=true|- _=>apply N.leb_le in L end.
intros s r t k M;refine(Ylfc _ _ _ _ M _ r t k).
intros body ls rt(vs&Args&Look&_);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>destruct(QdKY.YkcM _ _ _ _ _ _ _ _ 0%nat YGD One w QdPi.YkuH Look eq_refl(QdKY.YkcE s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> &K);refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.
End Sites.
End QduY.
Module QduZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN Qbn.
Open Scope N_scope.
Import QJ.
Import Ast.
Import Qbx QduU Qyn.
Local Opaque Yi evaluate source_work.
Import QduX.
Import lemmas.
Import QduY.
Definition total_requests:=Eval vm_compute in match call_site_quote(YliN list_fee) (YaI fast_leaves)QdPi.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb1 F YA QdPi.requests total_requests.
Proof. refine(Yaak(YliN list_fee) (YliO list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QduZ.
Module Qdua.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QdKZ QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 Qao QN Qbx Qbn QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qdu6 QduU.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YlhN g b)(Yda(YaI fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YVQ ->List.nth_error args j=Some scan_address ->leaf_loop_fee g(counted_call f args i_key)=Some price -> @Yb1 F YA(While g(counted_call f args i_key)) (YA(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(Yda _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YlhO g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(YdY _ fast_sound _ _ Q a x y i Ma).
- apply(Ykca YVQ f args i_key(Var Local Yktz)32 j);[exact YkcT|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykcb _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End Qdua.
Module Qdub.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QQ QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN QQ Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QduB QduM Qdtz QduU QduZ Qfl Qaw Qah.
  Import Qdua.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QduN.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaI fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Yhi root start(YaI fast_leaves).
Proof. intros f ps p sh n D Q;apply Ydr;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:QduN.funded start.
Lemma tx_loop_reached:YbZ QG.entry_call start YliB QduN.fee.
Proof. exact(QduN.tx_priced start Ms Base Fund). Qed.
Lemma payload_reached:YbZ QG.entry_call start payload thin_payload_fee.
Proof.
refine(YUL _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QduN.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ydr;change(leaf_loop_fee(Yku3 YliC) (loop_part YliC)=Some price)in P.
exact(root_loop(Yku3(site Yku2 payload))_(Yku4(site Yku2 payload))_ price Yktr(proj2(proj2(proj2 Yku5)))P).
Qed.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Yhi QG.entry_call start(YaI thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaI,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkuQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydr,requests_work. }
apply Ydr;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match Yda(YaI thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->QduN.funded(set_clock k s0) ->YbZ QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as B.
refine(YMu _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
Print thin_payload_fee. Print thin_merkle.
End Qdub.
Module Qduc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import Qu3 Qan QmQ QcW QcB.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "nodedb_build") &&bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaD transaction_array_mark YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YL6 a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaD transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaD transaction_array_mark Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR transaction_array_mark Ykd array_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Qduc.
Module Qdud.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ Qduc.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs Qduc.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaD transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached Ynw c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qdud.
Module Qdue.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QaY Qduc QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs QaHn QaHq Qdud QaHo QaHp.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1m.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->reached Ynw c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Ynw c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1m t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Ynw in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaR _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Ynw c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaR _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End Qdue.
Module Qduf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ Qduc QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qbs QaHn QaHq Qdud QaHo QaHp Qqp Qfd Qe3 Qce QbH.
Example post_decoder_floor_checks:excludes_site Ynb Yno Ynw=true/\ check_marks[]Ynw=true/\Yg8 Ynw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->YaJ low(globals c) ->reached Ynw c p u ->transaction_array_mark p=true ->YaJ low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(Yom Ynw c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)Ynw c q y C NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists d c base,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\ reached Ynw c p u/\ Yn d base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya c(strlit "si")si/\memory c si=panSem.Word(Yac si(n2w 96)) /\ memory c(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\ w2n si+96<=w2n array/\w2n(Yac si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc41 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc4F input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yn in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yn in Arr;rewrite Arr in H;injection H as<-.
unfold Yc4B in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc47 in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End Qduf.
Module Qdug.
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
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz.
End Qdug.
Module Qduh.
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
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1.
Import QaJ3 QaJ4 QaJ5 QaJ6 Qdug QaJ7 QaJ2.
End Qduh.
Module Qdui.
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
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8 QaLX Qduh.
End Qdui.
Module Qduj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ Qduc.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs Qduc.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaD transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached root start Ynw c/\reached Ynw c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qduj.
Module Qduk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY.
Import asm.
Import QxR.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs.
Definition attempt_mark(p:prog 64):=match p with|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers") |_=>false end.
Definition YliP f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaD attempt_mark YliP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached root start Ynw c/\reached Ynw c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark YliP a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ attempt_excluded_callers Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|];split;[eapply reached_child;[exact At|eapply seq_right_run;eassumption]|eassumption].
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs QaHn QaHq Qdud QaHo QaHp.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QaM QJ QQ Q3a Q2t Q5i QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QLW QaGp QaGk QaGi QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHC QaHB QLW QxR QaHF QaHE QjN QaHn QaHK QaHH Qbs QaHr Qdue QaLX QaJ7 QaIU Qduf.
Local Opaque guestAst evaluate_decls.
Import QaHq QaHp QaHo Qdui Qduj.
End Qduk.
Module Qdul.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw Qdue Qduc QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaV0 QcB Qan Qar.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists t,reached Ya1m t p u/\mapped t/\YZ t/\Yb5 t YcZ YcY YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End Qdul.
Module Qdum.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM Qda Qbg QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdud Qduc Qav QxR Qbs QbN.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaR _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End Qdum.
Module Qdun.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QaM QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QjN QxR Qdum.
Local Transparent Yi.
Lemma forwards_attempt_l1:forwards_attempt_input(Yh guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(Yh guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(Yh guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(Yh guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(Yh guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(Yh guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(Yh guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input Ya1m.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One); [vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qdun.
Module Qduo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM Qbg QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qduc QxR Qbs Qdum QZ Qdd QTP.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(YjY(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(YgT _ _ _ H)as(ptr& ->);pose proof(YlY _ _ _ _(Ybj _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya3 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End Qduo.
Module Qdup.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM Qam QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdud Qduc Qav QxR Qbs QZ Qdd QTP Qduo QtK.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers") [YjY(strlit "si")72;YjY(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YPm _ _ _ _ _ _ _ E)as(Test&_).
destruct(YQu _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yl s si 72=panSem.Word arr/\Yl s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YjY(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YjY(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(YgT _ _ _ A)as(arr& ->);destruct(YgT _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)A)|].
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End Qdup.
Module Qduq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM Qbg QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qduc QxR Qdup QQ QtU QaHU Qg2 QaB Qar.
Import Parameters.
Import QaB ProtectedGlobal.
Import alignment.
Import Qduo Qdup QaVy QaS QmQ Qag.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys:keeps_key(strlit "keccak_st")YWF headers_body&&keeps_key(strlit "keccak_pad")YWF headers_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:mapped s ->YZ s ->YaJ(N.max(w2n si+96)(w2n pl+136))(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached Qduo.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\YZ v/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\ YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O) (other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YclE en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yao _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yao _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qduq.
Module Qdur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN Qduc Qduf QaS.
Local Opaque guestAst evaluate_decls.
Import Qan Qar Qdul Qdun Qduo Qdup Qduq.
Theorem installed_after_headers input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base v,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached headers_after v p u/\mapped v/\YZ v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord YcZ) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord YcY) /\ w2n YG<=w2n si<=w2n pl/\ exists d c,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\Yn d base/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(t&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:YZ b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaJ(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w YcZ YcY Mb Ab Fb Siv Plb Ob ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord YcZ));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord YcY));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End Qdur.
Module Qdus.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QaM QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdud Qduc Qav QxR Qbs Qdup QtK.
Definition payload_gas_suffix:=match headers_after with|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.
Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:code s=Yi ->excludes_site transaction_array_mark outside_array_callers a=true ->reached(Seq a b)s p u ->transaction_array_mark p=true ->exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
End Qdus.
Module Qdut.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM Qda Qbg QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdud Qduc Qav QxR Qbs QZ Qdd QTP QaNZ QtK Qdus QaWE.
Definition gas_limit_args:= [YjY(strlit "pl")88;YjY(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:code s=Yi ->Ya s(strlit "pl")pl ->Yl s pl 88=panSem.Word limit ->reached payload_gas_suffix s p u ->transaction_array_mark p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\5000<=w2n limit/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(YjY(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(YjY(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(YgT _ _ _ A)as(lim& ->);destruct(YgT _ _ _ B)as(parent& ->).
pose proof(YlY _ _ _ _(Ybj _ _ _(n2w 88)P)A)as L;change(Yl s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as<-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Ycle,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Ycle,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Yclk en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(Ycle,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);pose proof(Yclh en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YcRf _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(Ycle,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qdut.
Module Qduu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QaM QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdud Qduc Qav QxR Qbs Qdum Qdup QAH QtK Qdus.
Definition layout_view {F} (s:state 64 F)l g:= (FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yi ->reached b s p u ->transaction_array_mark p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true -> (forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark)as(z&E&Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v&V&H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(YcRj _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,Qduo.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End Qduu.
Module Qduv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaM QJ QQ Qad QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN Qduc QaS.
Local Opaque guestAst evaluate_decls.
Import Qan Qar Qdur QaWD Qdut Qduu.
Theorem YliQ input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base b,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached db_bindings b p u/\mapped b/\YZ b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\ YaJ(N.max(w2n si+96)(w2n pl+136))(globals b) /\ FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord YcZ) /\ FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord YcY) /\w2n YG<=w2n si<=w2n pl/\ Yl b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\ exists d c,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\Yn d base/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)as(base&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Saved).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(YlT _ _ _ _ R),(YlT _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Ycld input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yl v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yl in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);rewrite Yq by(change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(YlT _ _ _ _ Rb),(YlT _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaH;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yl in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qduv.
Module Qduw.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QaW QHj QG Qbd Qduc QaWF Qbs QbN.
Definition YliR:=Qduc.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:forallb(YaD YliR db_off)(functions guestAst)=true/\ Ye1(fun p=>negb(separated YliR db_off p))QG.entry_call=[] /\ YdXD YliR db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YliS {F}(s t:state 64 F):code s=Yi ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed&_&Safe).
destruct(Ya3 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdXF _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaR _ _ Closed _ _ _ _(YfE _ _ _ _ C Child)Off Tail);discriminate.
Qed.
End Qduw.
Module Qdux.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ.
Import QG2 QaW QHj QG Qbd Qduc QaWF Qduw QJ5.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/f=strlit "process_transaction")).
Definition watch:=QJ5.transaction_array_mark.
Lemma YliT:forallb(cut_entry YliR watch pre_tx)(functions guestAst)=true/\ YfA YliR watch pre_tx QG.entry_call=true/\ Ye1 YliR QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdux.
Module Qduy.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QaW QHj QG Qbd QaWF Qbs QbN Qduw Qdux Qhz.
Definition YliU:=Yh guestFn_nodedb_build.
Definition YliV(p:prog 64):=match p with|Dec k _ _(Seq(While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") &&bool_decide(f=strlit "htab_new") |_=>false end.
Definition YliW f:=db_off f&&negb(bool_decide(f=strlit "nodedb_build")).
Definition YliX f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma YliY:forallb(cut_entry YliR YliV YliX)(functions guestAst)=true/\ YfA YliR YliV YliX QG.entry_call=true/\ YfA YliR YliV YliX YliU=false/\ forallb(YaD YliV YliW)(functions guestAst)=true/\ YdXD YliV YliW YliU=true/\ excludes_site YliV YliW YcRM=true/\YliV YliU=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma YliZ {F}(s t:state 64 F):code s=Yi ->reached YliU s YliU t ->s=t.
Proof.
intros C Path;destruct YliY as(_&_&_&Closed&Safe&_&Hit).
destruct(Ya3 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdXF _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaR _ _ Closed _ _ _ _(YfE _ _ _ _ C Child)Off Tail);congruence.
Qed.
Lemma Ylia {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start YliU u ->exists b,reached QG.entry_call start db_bindings b/\reached db_bindings b YliU u.
Proof.
intros C At;destruct YliY as(Check&Init&Bad&_).
destruct(Yfu _ _ _ Check _ _ _ _ C Init Bad At)as(q&b&Mark&Seek&Next).
pose proof(Yc7 YliR _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 YliT))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qduy.
Module Qduz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew.
Lemma capacity_test_value {F}(s:state 64 F)n cap:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->eval s Ya4c=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ya4c YOI Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap<? 2*n+2);reflexivity.
Qed.
Theorem Ylib {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->ceiling<dimword 64 ->(exists j:N,w2n cap=2^j) ->evaluate(YOI,s)=(None,t) ->exists final,Ya t(strlit "cap")final/\2*n+2<=w2n final<=ceiling/\(exists j:N,w2n final=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max Fits;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap ->Len Cap Hi Pow Run;change(evaluate(While Ya4c(Ya4V(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(Ya4W(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yat;[discriminate|exact Len]|apply YaS| | |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
destruct Pow as(j&P);exists(j+1);change(w2n(n2w(w2n cap*2):word 64)=2^(j+1));rewrite w2n_n2w,N.mod_small by lia;rewrite N.pow_add_r,<-P;reflexivity.
- injection Run as<-;exists cap;auto 6.
Qed.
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
Import QiF QN QT Qa7 Qbg Qap Qbe QgI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import Q8B QaBh Qab QiP Qbe QaQ.
Import Parameters.
Import QaNN Qew.
Lemma Ylic {F}(s t:state 64 F)n:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->evaluate(YOI,s)=(None,t) ->exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296/\(exists j:N,cap=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(Ylib s t n(n2w 4)4294967296 N C ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(exists 2;reflexivity)E)as(w&Out&Bounds&Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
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
Import QN QT QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QN Qbg Qew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew.
Import Parameters SourceSemantics.
Import QJ.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qew.
Import Parameters SourceSemantics.
End Qduz.
Module Qdv0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qa09 Qew.
Import Parameters SourceSemantics.
Import QQ Qay QdsX QaHh QaHi Qlw QbT Qu6.
Import extra.
Import QbM QeQ Qao QaNO Qduz QdsY QJ Qaj QaEZ Qad Qae.
Lemma Ylid {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :mapped s -> (forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->QJ.entry_call s f args body ls ret ->let entry:=set_locals ls(dec_clock s)in QbT.Ybq entry body a/\ forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) -> (forall(u:state 64 F)v,mapped u ->post v u ->QbT.Ybq(set_var key v(set_locals(locals s)u))tail b) ->QbT.Ybq s(DecCall key sh f args tail) (YA(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _)eqn:Ar;[|injection W as<-;lia];destruct(clock s=?0)eqn:Tick;[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(Yaz YA callee_body entry)as[j J];rewrite J in W;lazymatch entry with set_locals ?ls _=>assert(Site:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|];split;[unfold lookup_code;rewrite(proj1 M),L,Ar;reflexivity|apply N.eqb_neq;exact Tick]);destruct(call ps body ret ls eq_refl Site)as[paid returns]end;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
clear Ar Args Tick.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(Yaz YA tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
  Lemma Ylie {F}(s:state 64 F)tab keys nodes order cap n:sourceBase<=w2n tab ->2*n+2<=cap ->YKJ s tab keys nodes order cap 0 ->(exists j:N,cap=2^j) ->n<=1048575.
Proof.
intros Low Enough Index(j&Pow).
destruct Index as[(_&_& (( (A&B&C) &D&E&_) &_))|(pos&next&_&Bound&_)];[|lia].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low.
destruct(N.lt_ge_cases j 22)as[L|H].
- assert(2^j<=2^21)by(apply N.pow_le_mono_r;lia);lia.
- assert(2^22<=2^j)by(apply N.pow_le_mono_r;lia);lia.
Qed.
Theorem Ylif {F}(s:state 64 F)tab n:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ybq s(Yh guestFn_nodedb_build)returning_price.
Proof.
intros M Hp Range Al Nn Small r t k E Nt W;change(k<=db_count_price 1048575);unfold db_count_price.
apply(Ypt(strlit "cap")One(panLang.Const(n2w 4)) (Seq YOI Ya6F)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(Yxw YOI Ya6F en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc3W F en o u h M).
- intros mid Made;pose proof(YI _ en _ _ Made M)as Mm.
destruct(Ylic en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(YgH(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YOI eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yn mid tab)by(unfold Yn;rewrite G;exact Hp).
apply(Ylid _ _ _ _ db_iter _ _ mid(fun _ _=>n<=1048575));[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc3b _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcRE c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)as(_& (keys&nodes&order&Index) &_).
exact(Ylie u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow).
+intros u val Mu Bound o z h Run Ok Work.
pose proof(counted_database_iter(set_var(strlit "t")val(set_locals(locals mid)u)) (n2w n)Mu ltac:(apply Yat;[discriminate|exact Fixed])o z h Run Ok Work)as Cost.
rewrite w2n_n2w,N.mod_small in Cost by(change(n<18446744073709551616);lia).
refine(N.le_trans _ _ _ Cost _);unfold db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Bound.
Qed.
End Qdv0.
Module Qdv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ Qay QbT QdsY QZ QTP Qdd QJ Qa0B.
Definition witness_database_args off:=[YjY(strlit "si")off;YjY(strlit "si")(off+8)].
Import Qdv0 QdsY QaNS.
Import alignment.
Theorem Ylig {F}(s:state 64 F)si off n p ls rt high st pad out:Yqp s high st pad out ->mapped s ->Ya s(strlit "si")si ->Yl s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->QbT.Ybq(set_locals ls(dec_clock s))p returning_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si Cell Small(vs&Args&Look&Fuel);rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(YjY(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YjY(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(YgT _ _ _ B)as(count& ->).
pose proof(YlY _ _ _ _(Ybj _ _ _(n2w(off+8))Si)B)as Match.
change(Yl s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch goal with|- QbT.Ybq ?entry _ _=>set(en:=entry)in*end.
assert(Count:Ya en(strlit "n")(n2w n))by reflexivity.
exact(Ylif en tab n M Hp(conj Base Cap)Al Count Small).
Qed.
End Qdv1.
Module Qdv2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ Qay Qaa QbT QZ QJ Qa0B QaNL.
Import alignment.
Import QaNS QaNT Qbs Qav Qduy QdsY Qhz QbN Qaf Qdv1.
Lemma witness_step {F}(s u:state 64 F)off key q si n high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s YliU u ->Ybq u YliU returning_price \/exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\ reached q(set_var key ret(set_locals(locals s)t))YliU u.
Proof.
intros M W Si Cell Small At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(YfE _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>pose proof(Ylig s si off n pc ls rt high st pad out W M Si Cell Small H)as Cost;destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(YliZ _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem Ylih {F}(s u:state 64 F)si n m high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yl s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcR8(strlit "nodedb"))s YliU u ->Ybq u YliU returning_price.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(witness_step s u 40(strlit "nodedb")_ si n high st pad out M W Si N0 N1 Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcRL s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(witness_step b u 56(strlit "codedb")_ si m high st pad out Mb Wb Sib Code M1 Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct YliY as(_&_&_&Closed&_&Off&Hit).
pose proof(YN _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YI _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaR _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
End Qdv2.
Module Qdv3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT Qaa QaM QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN Qah Qaw QaZ QJ5.
Local Opaque guestAst evaluate_decls.
Import Qan QaV5 Qduv QaNS QUd Qah Qaw QaNL QjN QaWF Qd4 QbY Qduc Qdv2 Qduy QdsY Qduw QJ.
Theorem early_price input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->YbZ QG.entry_call(set_clock k s0)YliU returning_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ylia start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(Qduc.transaction_array_heap start caller db_bindings Map(Yaa _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(Qduv.YliQ input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)as(base&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Save).
pose proof(YliS b caller(proj1 Mb)Self)as<-;change(reached(YcR8(strlit "nodedb"))b YliU u)in Rest.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
set(high:=N.max(w2n si+96)(w2n pl+136))in*.
assert(A:w2n si+96<=high)by apply N.le_max_l.
assert(B:w2n pl+136<=high)by apply N.le_max_r.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yy)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YcFo(set_clock k s0)d Yf4 M(Yaa _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(YcFo(set_clock k s0)b db_bindings M(Yaa _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc22 input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->exists n,Yl b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(Ychl input ctxt s0 k d c base name off Choice D Site Dec Hp)as(n&H&Nn).
fold si in H;exists n;split;[|exact Nn];unfold Yl;rewrite Save;[exact H| |];destruct Choice as[(_& ->)|(_& ->)];rewrite Yq by lia;lia. }
destruct(Counts(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as(n&N0&N1).
destruct(Counts(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as(m&M0&M1).
assert(W:Yqp b high YcZ YcY out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).
exact(Ylih b u si n m high YcZ YcY out Mb W Sb N0 N1 M0 M1 eq_refl eq_refl ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End Qdv3.
Module Qdv4.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QHj QG Qbs QbN Qdtz QaIw.
Import words.
Definition towards {F} p(s:state 64 F):=exists u,reached p s YNA u.
Lemma Ylii {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->towards p s ->False.
Proof.
intros M A(u&H);pose proof(YaR _ _ hash_exclusions _ _ _ _ M A H)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
Lemma Ylij {F} p(s:state 64 F):towards p s ->Ylgi p=false ->exists q t,child_run p s q t/\towards q t.
Proof.
intros(u&H)A;destruct(Ya3 _ _ _ _ H)as[(-> &_)|(q&t&C&T)].
- rewrite tx_loop_body_marked in A;discriminate.
- exists q,t;split;[exact C|now exists u].
Qed.
Lemma Ylik {F} p q(s:state 64 F):code s=Yi ->no_hash p=true ->towards(Seq p q)s ->exists t,evaluate(p,s)=(None,t) /\towards q t.
Proof.
intros M A H;destruct(Ylij _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exfalso;exact(Ylii _ _ M A T)|eauto].
Qed.
Lemma Ylil {F} p q(s:state 64 F):code s=Yi ->no_hash q=true ->towards(Seq p q)s ->towards p s.
Proof.
intros M A H;destruct(Ylij _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exact T|exfalso;exact(Ylii _ _(YfE _ _ _ _ M C)A T)].
Qed.
Lemma dec_to {F} k sh e q root(start s:state 64 F):reached root start(Dec k sh e q)s ->towards(Dec k sh e q)s ->exists val,eval s e=Some val/\reached root start q(set_var k val s) /\towards q(set_var k val s).
Proof.
intros R H;destruct(Ylij _ _ H eq_refl)as(a&t&C&T);inversion C;subst;eexists;split;[eassumption|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]].
Qed.
Lemma Ylim {F} k sh f args q root(start s:state 64 F):code s=Yi ->outside_hash f=true ->reached root start(DecCall k sh f args q)s ->towards(DecCall k sh f args q)s ->exists vs b ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\ towards q(set_var k val(set_locals(locals s)z)).
Proof.
intros M O R H;destruct(Ylij _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;exact(Ylii _ _(YfE _ _ _ _ M C) (YeI _ _ hash_exclusions _ _ _ _ _ _ M E O)T)end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 5 eexists;split;[exact Args|split;[exact Look|split;[eapply reached_child;[exact R|eapply bound_run;exact E]|split;[eassumption|split;[reflexivity|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]]]]end.
Qed.
Lemma call_to {F} f args root(start s:state 64 F):reached root start(panLang.Call(Some(None,None))f args)s ->towards(panLang.Call(Some(None,None))f args)s ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\towards b(set_locals ls(dec_clock s)).
Proof.
intros R H;destruct(Ylij _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 3 eexists;split;[exact Args|split;[exact Look|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]end.
Qed.
End Qdv4.
Module Qdv5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp.
Import alignment.
Import QaHt QaHu QaHv QaHy QaI2 QaI3 QaI1 QaI4 Qdv4.
Lemma Ylin {F}root(start s:state 64 F)key e tail n hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->reached root start(DecCall key One(strlit "alloc")[e]tail)s ->towards(DecCall key One(strlit "alloc")[e]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ towards tail b.
Proof.
intros M H Fit Small V At E;destruct(Ylim _ _(strlit "alloc")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with towards _ ?x=>exists x end;split;[exact Here|].
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit Body)).
Qed.
Lemma YLk {F}root(start s:state 64 F)key tail hp:mapped s ->Yn s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->towards(DecCall(key)One(strlit "heap_mark")[]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yx b=Yx s/\ towards tail b.
Proof.
intros M H At E;destruct(Ylim _ _(strlit "heap_mark")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with towards _ ?b=>exists b end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];exact Body.
Qed.
End Qdv5.
Module Qdv6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QduN Qdv4 Qdv5.
Lemma array_prefix {F} (origin start s:state 64 F)hp n:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc91 s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->towards Yc91 s->funded origin.
Proof. intros Whole M Site H Lo Hi Nw Cap E.
destruct(YLk payload_hash_body start s(strlit "m2")Yc90 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Ylin payload_hash_body start b(strlit "roots")(Yc8w "ntx")Yc8z(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc92 b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;lia]].
Qed.
Lemma tx_path_bound {F} root(start s:state 64 F)pl txs n:reached root start Y55 s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Y55 s ->exists b,reached root start Yc91 b/\towards Yc91 b/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc93 s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc93 c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End Qdv6.
Module Qdv7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ QaZ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL.
Definition payload_hash_body:=Yh guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc6J op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\ forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qdv4 Qdtz QaIt QaIv.
Lemma Ylio {F} root(start:state 64 F)ch width:mapped start ->w2n ch+width<=dimword 64 -> (forall p st,reached root start p st ->Yc6K p=true ->YaJ(w2n ch)(globals st)) ->forall ops,forallb(field_fits width)ops=true ->forall tail(s:state 64 F),Ya s(strlit "ch")ch ->reached root start(emit_field_prefix ops tail)s ->towards(emit_field_prefix ops tail)s ->exists u,reached root start tail u/\towards(tail)u/\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);destruct(Ylik(Yc6J op)_ _(YN _ _(proj1 M)_ _ At)ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc6J op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(Yy4 _ _ _ _ Call))).
destruct(IH Next tail b ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem Ylip {F}(start s:state 64 F)ch:mapped start ->YaJ(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->towards(payload_chunks_body)s ->exists u,reached payload_hash_body start payload_extra_stage u/\towards(payload_extra_stage)u/\ locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(Ylio payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s Ch At E).
intros p st Path Mark;refine(Yom payload_hash_body start _(proj1 M)_ Yc6K field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem Yliq {F}(start s:state 64 F)ch pl scratch n:mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->towards(payload_extra_stage)s ->exists u,reached payload_hash_body start Y55 u/\towards(Y55)u/\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(Ylik Yc8Y _ _(YN _ _(proj1 M)_ _ At)eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc8Y s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc8b start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc8c s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(Yy4 _ _ _ _ Call))as L.
destruct(Ylio payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc8a;rewrite Mark;reflexivity)Yc8Z Good Y55 z ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yq;lia.
Qed.
End Qdv7.
Module Qdv8.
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
Import QU QiB QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaJ6 Qdv4 Qdv5 Qdv7.
Theorem Ylir {F}(s:state 64 F)hp pl out scratch n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->towards payload_hash_body s ->exists u,reached payload_hash_body s Y55 u/\towards Y55 u/\ Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(dec_to(strlit "raw")One(Yc8X 0)Yc9T payload_hash_body s s(reached_root _ _)Run)as(v&_&Site&Alloc).
set(b:=set_var(strlit "raw")v s)in*.
set(sz:=Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)]:exp 64).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[sz]payload_chunks_body).
destruct(YLk payload_hash_body s b(strlit "mark")alloc hp M H Site Alloc)as(a&A&Ma&La&Da&AllocRun).
assert(Ha:Yn a hp)by(unfold Yn;rewrite(f_equal snd Da:globals a=globals b);exact H).
destruct(Ylin payload_hash_body s a(strlit "ch")sz payload_chunks_body 608 hp Ma Ha Hi ltac:(vm_compute;reflexivity)eq_refl A AllocRun)as(c&At&Mc&Lc&Mem0&_&Lim&_&Body).
assert(Mem:memory c=memory b)by exact(eq_trans Mem0(f_equal fst Da)).
assert(Fit:w2n hp+608<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 608)));lia).
assert(Ch:Ya c(strlit "ch")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Vars:forall x w,strlit "ch"<>x ->strlit "mark"<>x ->Ya b x w ->Ya c x w).
{ intros x w X Y Z;unfold Ya;rewrite Lc,La,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact Z. }
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylip s c hp M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yq;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(Yliq s x hp pl scratch n M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&AtU&Tail&Lu&W).
exists u;split;[exact AtU|];split;[exact Tail|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros addr Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End Qdv8.
Module Qdv9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1.
Import QaJ3 QaJ4 QaJ5 QaJ6 QduN Qdug QaJ7 QaJ2 Qdv4 Qdv6 Qdv8.
Lemma stage_path {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaJ(w2n ch)(globals start) ->reached payload_hash_body start Y55 s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->towards Y55 s ->funded origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Yom payload_hash_body start _(proj1 M)_ Yc9B tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(array_prefix origin start b hp n Whole M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem payload_path_funds {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc9W(memory s)pl hp scratch ->towards payload_hash_body s ->funded origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylir s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc9X s b hp scratch pl)as Cell1.
exact(stage_path origin s b hp pl txs ntx Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap Body).
Qed.
End Qdv9.
Module QdvA.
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
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8 QaLX QduN Qduh QaUw Qdv4 Qdv5 Qdv9.
Lemma path_field {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc8N s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc9W(memory s)pl hp scratch ->towards Yc8N s ->funded origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc8H 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc8O s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(payload_path_funds origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem path_request {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin YVM s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJt(memory s)si ch scratch ->towards YVM s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc8N Yc8M).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YLk YVM s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Ylin YVM s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(Ylil Yc8N Yc8M c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys YVM s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc8N c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(path_field origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJr _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem main_path_funds {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJt(memory s)si hp scratch ->towards payload_hash_call s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YchH _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(path_request origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QdvA.
Module QdvB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qbs Qdtz.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->Ylgi p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached root start Ynw c/\reached Ynw c p u.
Lemma crosses_sequence a b:excludes_site Ylgi outside_hash a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ hash_exclusions _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:Ylgi(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ hash_exclusions _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ hash_exclusions q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ hash_exclusions Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdvB.
Module QdvC.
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
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY QU.
Import asm.
Import QxR.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs.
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
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq Qdud QaHo QaHp.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QaM QJ QQ Qad Q3a Q2t Q5i QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QLW Qad Qae QaGp QaGk QaGi QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHC QaHB QLW QxR QaHF QaHE QjN QaHn QaHK QaHH Qah Qaw Qbs QaHs QaHr Qag QaUv QaUw Qdue QaLX QaJ7 QaIU Qduf.
Local Opaque guestAst evaluate_decls.
Import QaHq QaHp QaHo QaV0 QaUy Qdui Qduj QduN Qaw QY.
Import Qdv4 Qdv5 QdvA QdvB Qdtz QaIw.
Theorem decoder_path_funds input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YNA u ->funded(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(QdvB.main_crosses_decoder HostMemory _ start _ u YNA M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YchF input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Ylin Ynw c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached Ynw c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(Ylil payload_hash_call Ya1m h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yac fin(n2w 32))).
{ pose proof(YchS start d M(Yaa _ _ _ D)At)as Ad.
pose proof(Qaw.YbLR d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(YchV _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(main_path_funds start h si fin(Yac fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash).
Qed.
End QdvC.
Module QdvD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN QQ Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QduB QduM Qdtz QduU QduZ Qfl Qaw Qah.
  Import Qdua Qdub QdvC.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YliB u ->QduN.funded start.
Lemma tx_loop_reached:YbZ QG.entry_call start YliB QduN.fee.
Proof. intros u r t k At;exact(QduN.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:YbZ QG.entry_call start payload thin_payload_fee.
Proof.
refine(YUL _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QduN.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ydr;change(leaf_loop_fee(Yku3 YliC) (loop_part YliC)=Some price)in P.
exact(root_loop(Yku3(site Yku2 payload))_(Yku4(site Yku2 payload))_ price Yktr(proj2(proj2(proj2 Yku5)))P).
Qed.
Lemma thin_env:Yhi QG.entry_call start(YaI thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaI,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkuQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydr,requests_work. }
apply Ydr;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YbZ QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as B.
refine(YMu _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>decoder_path_funds input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End QdvD.
Module QdvE.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ Qa3e QbY Qq4 Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qfl.
Import Classical_Prop.
Import Qdtx Qdub.
Import Qdtw QbY.
Definition Ylis(p:prices)cap n:=covered_starts(fun _ _ s0 k=>limited(set_clock k s0)cap ->Yanx QG.entry_call(set_clock k s0)(Y4Y p) ->YbZ QG.entry_call(set_clock k s0)Yjs n).
Definition full(p:prices)hashes block:=Qdtx.fast_attempt_rest+hashes+p Init+p Header+block.
Definition cost(p:prices)hashes block:=(1+(p Main+thin_merkle+(full p hashes block+119))).
End QdvE.
Module QdvF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qay FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM QAf.
Open Scope N_scope.
Import IRPreSettled QdKr QdjJ QeC Qfo Q7h.
Local Opaque evaluate Yi guestAst source_work.
Import QeN.
  Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(YHv trial_text accounted 60 p[])else None.
Lemma code_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "get_code"))=Some(Yh guestFn_get_code).
Proof. vm_compute;reflexivity. Qed.
Definition special_row(f:mlstring):option N:=if bool_decide(f=strlit "get_code")then Some QdjL.code_price else None.
Definition scan_open:=List.map strlit["idx_start_account";"add_balance_change";"add_nonce_change";"add_code_change";"bal_ensure_account"].
Import QdjM.
Definition account_rate:N:=3000000000000.
Definition scan_cost:=partial_quote account_rate scan_quote scan_open special_row 60 YbX.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:partial_quote account_rate scan_quote scan_open special_row 60 YbX=Some scan_fee.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Ybt 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(Ykg0 F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque partial_quote scan_quote account_rate scan_fee YbX.
Theorem account_settled:settled root start 0 account_rate YbX scan_fee.
Proof.
refine(YlTJ root start 0 account_rate scan_quote scan_open scan_quote_ok special_row _ 60 YbX scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold special_row;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof code_port as J;rewrite D in J;injection J as ->. intros[= <-].
apply Yri;[vm_compute;reflexivity|exact(Ydr _ _ _ _ QdjL.code_budget)].
Qed.
End Account.
End QdvF.
Module QdvG.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QQ QdH QFO QGW QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QU QQ QJ Qab Qnu QN QaT QaJ Qat QiA QlQ QZ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QaD Qau QlM Qdjv QJe.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QQ QdH QFO QGW QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 QiA QlQ QyD QJ QeC Qfo.
Import QaJ QaD Qhl QTD QnC.
  Definition lean_rate:N:=3000000000000.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbJ:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YA getc+(eq_fee+((1+(if1_fee+ (YA(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUs.get_60+ (1+(if2_fee+(1+((YA block_get+(QdUs.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbJ:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yak e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.YgW s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(QgJ.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QC5.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Qb3.Yai;right;split;reflexivity).
assert(In0:YD fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qaz5.YeVW en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUs.YP1 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Lemma low_set_row {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->Ybs lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(QM3.YkbU lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Ybs lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(low_set_row root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Import IRPreSettled.
Local Opaque op_rows.
  Lemma memeq_three {F}(root:prog 64)(start:state 64 F)a b w:w2n w=32 ->returned root start 0 lean_rate(strlit "memeq")[Var Local a;Var Local b;panLang.Const w]eq_fee.
Proof.
intros Wd s body ls rt z v j R M H En B J.
assert(w=n2w 32)as ->by(rewrite<-Wd,n2w_w2n;reflexivity).
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Tq:exists ret,op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]=Some(eq_fee,ret)).
{ pose proof parts_checked as K;apply andb_true_iff in K as(K&_);apply same_as_eq in K;unfold eq_walk in K.
destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|];[|discriminate K];cbn in K;injection K as ->;exists ret;reflexivity. }
destruct Tq as(ret&Tq).
assert(Le:j<=eq_fee).
{ refine(proj1(YEH root start(op_rows decoder_rows)(op_rows_hold root start decoder_rows(decoder_given root start))(strlit "memeq")_ eq_fee ret _ vs body ls rt s[]_ z j _ R M(knows_none _ s)eq_refl V L B _ J));[|discriminate].
exact Tq. }
assert(body=Yh guestFn_memeq)as ->.
{ assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "memeq"))=Some(Yh guestFn_memeq))by(vm_compute;reflexivity).
unfold lookup_code in L;destruct(FLOOKUP Yi(strlit "memeq"))as[[ps[b0 r0]]|];[|discriminate L];cbn in D;injection D as ->.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;reflexivity. }
destruct(YdS(Yh guestFn_memeq)(set_locals ls(dec_clock s))z _ ltac:(vm_compute;reflexivity)M H B eq_refl)as(Rz&Hz).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in Rz;nia|exact Hz].
Qed.
End QdvG.
Module QdvH.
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
Import QN QT Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ Qac Qaf Qag.
Import list.
Import QN QT Qbe Qf0 Qab QaQ QQ QJ Qaf Qef.
Import panSem.
Import QeN Qav Qaq QbX QG Qaf QJ QaX QQ Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QG Qag QQ Qaf QJ QN QT Qby QaH QaX Qaq Qac QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Qas Qt5.
Import SiteTracker.
Import alist.
Import Qca QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qc6 Qbq Qfs Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QjR QiP.
Import QNI QKL Qas Qav Qat Qby QN QT QJ Qag QG QQ QaX Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI QYN Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk Qaf QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qca QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qc6 Qbq Qfs.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc Qaq QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf Qav QG2 QHj QG QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM Qca QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qaf Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac Qaq.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA Qc6 Qfs QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l QbRy Qac Qag.
Import QPP QQh Qow Qaq Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb Qaf QaMp QAJ QQ Qca QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG.
Import Qag Qca Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qpd Qgs QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 QfI QcG Q7Y.
Import QcII Qh5.
Import Qcpy Qq5.
Import Qcpk.
Import QeN Qef QaM Qdc ProtectedGlobal QaX Qaq QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QjR Qc6 QiP.
Import QXL QX6.
Import QYm.
Import QYB QYO Qac QdO Qab QaQ QT Qag QQ Qaf QJ QN QED Qat QiN Qas QG QaT Qav Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r QSB QbY QXq QPz QcqK Qsj.
Import QQb QcqP QG QJ QN QT QQ Qac Qaf QbY Qav Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qaq Qav Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QG QN QT Qaf Qac QaT QcvS QcvU Qctd Qat QdE8 Qr5 QcqK QPz QcqJ QcJ QdEE QcvM QdDs QdDt QdDu.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Qq2 QXq.
Import Qyj Qsj QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QjR QcJI QcJM QdF0 QcJw.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import QxV Qsx QoT Qhj Qem QeQ Qbq Qg2 Qfs Qav.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QG.
Import QN QgM QZ7.
Import Qc6.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import Qca SiteTracker Qjy.
Import QJ Qaf Qac Qef Qab QaM QjR Qag QT.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l Qa9 Qat QQ QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCf QdjQ QdjR QdjS QdjT QiA QdjX Qdk8.
Import QjR Qaq Qav SiteTracker Qdk9.
Import Qag Qdgs QzV IRPreSettled Qdha.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YbX.
Local Abbreviation mark_of p:=(fun q:prog 64=>QSs.Yj2 q p).
Definition users(f:mlstring):list mlstring:=Nat.iter 24 QAM.more_users[f].
Definition Ylit(u:list mlstring)(g:mlstring):bool:=negb(Qmz.in_list u g).
Lemma YRv {F}f p(safe:mlstring->bool)(x y:state 64 F):forallb(YaD(mark_of p)safe)(functions guestAst)=true ->excludes_site(mark_of p)(fun g=>bool_decide(g=f)||safe g)asb=true ->QTD.YJ1 p=true ->QSs.Yj2 p p=true ->option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some p ->panSem.code x=Yi ->reached asb x p y ->exists c z args ls rt,lreach asb x c z/\YJ c f args/\QJ.entry_call z f args p ls rt/\y=set_locals ls(dec_clock z).
Proof.
intros Closed Scope Own Self Port C At.
destruct(QuF.Yh9(mark_of p)(fun g=>bool_decide(g=f))safe Closed asb x _ y C Scope At Self)as(g&c&z&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst g.
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cz.
assert(b=p)as ->.
{ destruct En as(vs&_&Lk&_);unfold lookup_code in Lk;rewrite Cz in Lk;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate Port].
cbn in Port;injection Port as ->;destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as ->_ _;reflexivity. }
exists c,z,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(QTD.Yor p(set_locals ls(dec_clock z))y Own Self Cz In).
Qed.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition Yliu:=Eval vm_compute in users(strlit "add_balance_change").
Example balance_closed:forallb(YaD(mark_of balance)(Ylit Yliu))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example balance_scope:excludes_site(mark_of balance)(fun g=>bool_decide(g=strlit "add_balance_change")||Ylit Yliu g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example balance_own:QTD.YJ1 balance=true/\QSs.Yj2 balance balance=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yliv:=Eval vm_compute in users(strlit "add_nonce_change").
Example nonce_closed:forallb(YaD(mark_of nonce)(Ylit Yliv))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_scope:excludes_site(mark_of nonce)(fun g=>bool_decide(g=strlit "add_nonce_change")||Ylit Yliv g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_own:QTD.YJ1 nonce=true/\QSs.Yj2 nonce nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yliw:=Eval vm_compute in users(strlit "add_code_change").
Example code_closed:forallb(YaD(mark_of code_change)(Ylit Yliw))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_scope:excludes_site(mark_of code_change)(fun g=>bool_decide(g=strlit "add_code_change")||Ylit Yliw g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example code_own:QTD.YJ1 code_change=true/\QSs.Yj2 code_change code_change=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ylix:=Eval vm_compute in users(strlit "bal_remove_change").
Example drop_closed:forallb(YaD(mark_of drop)(Ylit Ylix))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example drop_scope:excludes_site(mark_of drop)(fun g=>bool_decide(g=strlit "bal_remove_change")||Ylit Ylix g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example drop_own:QTD.YJ1 drop=true/\QSs.Yj2 drop drop=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition get_users:=Eval vm_compute in users(strlit "get_code").
Example get_closed:forallb(YaD(mark_of getc)(Ylit get_users))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_scope:excludes_site(mark_of getc)(fun g=>bool_decide(g=strlit "get_code")||Ylit get_users g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example get_own:QTD.YJ1 getc=true/\QSs.Yj2 getc getc=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition kinds:=[BalanceList;NonceList;CodeList].
Definition Yliy(c:prog 64):bool:=let ok:=fun g(xs:list(exp 64))=>if bool_decide(g=strlit "bal_remove_change")then match xs with[_;panLang.Const a;panLang.Const b;_]=>existsb(fun k=>(w2n a=?Yvu k)&&(w2n b=?YtM k))kinds|_=>false end else true in match c with panLang.Call _ g xs=>ok g xs|DecCall _ _ g xs _=>ok g xs|_=>true end.
Example drop_args_checked:forallb Yliy(Qca.subs asb)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yliz c args:In c(Qca.subs asb) ->YJ c(strlit "bal_remove_change")args ->exists e1 e4 k,args=[e1;panLang.Const(n2w(Yvu k));panLang.Const(n2w(YtM k));e4].
Proof.
intros I Here;pose proof(proj1(List.forallb_forall _ _)drop_args_checked c I)as Ok.
assert(X:match args with[_;panLang.Const a;panLang.Const b;_]=>existsb(fun k=>(w2n a=?Yvu k)&&(w2n b=?YtM k))kinds|_=>false end=true).
{ destruct c;try contradiction Here;destruct Here as(-> & ->);unfold Yliy in Ok;rewrite bool_decide_eq_true_2 in Ok by reflexivity;exact Ok. }
destruct args as[|e1[|e2[|e3[|e4[|]]]]];try discriminate X;destruct e2;try discriminate X;destruct e3;try discriminate X.
apply List.existsb_exists in X as(k&_&Q);apply andb_true_iff in Q as(A&B);apply N.eqb_eq in A,B.
exists e1,e4,k;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Lemma YZ1 {F}(z:state 64 F)f args p ls rt ps:panSem.code z=Yi ->QJ.entry_call z f args p ls rt ->option_map fst(FLOOKUP Yi f)=Some ps ->exists vs,extra.OPT_MMAP(eval z)args=Some vs/\ls=FEMPTY|++ZIP(MAP fst ps,vs) /\List.Forall2(fun q v=>snd q=shape_of v)ps vs.
Proof.
intros C(vs&A&Lk&_)D;unfold lookup_code in Lk;rewrite C in Lk;destruct(FLOOKUP Yi f)as[[ps0[b0 r0]]|];[|discriminate D].
cbn in D;injection D as ->;destruct(_&&_)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
exists vs;split;[exact A|split;[reflexivity|]];clear - Lr;induction Lr;constructor;auto.
Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->account_row_facts y.
Local Abbreviation rate:=QdjN.account_rate.
Lemma Ylj0(y:state 64 F):account_row_facts y ->YDl(globals y).
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve& ((Ts&_) &_) &_).
destruct Ts as(hp&old&fresh&warm&H&Al&_);exact(ex_intro _ hp(conj H Al)).
Qed.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,row_tables y acc records) /\code_ready y/\YDl(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Y8 _ _ _ _ L))as Mz;pose proof(Facts c z L)as Fz.
split;[exact Mz|split;[exact Mz|split;[|split]]].
- destruct(YlTk z Mz Fz)as(acc&records&T);exists acc,records;exact(YlTj z y acc records eq_refl T).
- exact(YlTm z y(YlTl z Fz)eq_refl eq_refl eq_refl eq_refl).
- exact(Ylj0 z Fz).
Qed.
  Lemma Ylj1 p:arena_check YlQj p=true ->floor_ok p=true ->forall(s t:state 64 F)r,mapped s ->has_heap s ->YDl(globals s) ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s.
Proof.
intros Ck Fl s t r M H Al E S.
destruct(YdS p s t r Fl M H E(YGi r S))as(Le&Ht).
assert(Ok:successful r)by(destruct r as[[]|];try discriminate S;exact I).
assert(Keep:@Yb6z YDl F p).
{ refine(Yqo _ Ybl1 _ _ _ Ck).
exact(Yp4 YrI(@YtF YDl F)(@YE3 YDl Ybl1 F)YlQi YPq Ybl2). }
pose proof(Keep s t r M Al E Ok)as At.
destruct(YlQk s H Al)as(a&Ea),(YlQk t Ht At)as(b&Eb);rewrite Ea,Eb in*;lia.
Qed.
Definition Ylj2:list mlstring:=Eval vm_compute in strlit "bal_remove_change"::Qoj.YjQ drop.
Example drop_keeps:List.forallb(entry_ok(strlit "heap_ptr")(Qmz.in_list Ylj2))(functions guestAst)=true/\ keeps_key(strlit "heap_ptr")(Qmz.in_list Ylj2)drop=true.
Proof. vm_compute;split;reflexivity. Qed.
End Row.
End QdvH.
Module QdvI.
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
Import QN QT Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ Qag.
Import list.
Import QN QT Qbe Qf0 Qab QaQ QQ QJ Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import Qag QQ QJ QN QT Qby QaH QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qbq Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QjR QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ Qag QQ QaX QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qca QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem Qni QSF Qww QAw QaP Qf0 Qa2.
Import Qet Qbq.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QSA QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM Qca QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK.
Import QSA QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qag.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ Qca QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QkV.
Import Qag Qca Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 QfY Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QjR QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT Qag QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QQ QbY Qh5.
Import QY9 QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QjR QcJI QcJM QdF0 QcJw.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import QxV Qsx QoT Qhj Qem Qet QeQ Qbq Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import Qca SiteTracker Qjy.
Import QJ Qef Qab QaM QjR Qag QT.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCf QdjQ QdjR QdjS QdjT QiA QdjX Qdk8.
Import QjR SiteTracker Qdk9.
Import Qag Qdgs QzV IRPreSettled Qdha.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdvH QdkC QdkD.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YbX.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition one_rate:N:=1000000000000.
Definition list_open:=List.map strlit["bal_ensure_account";"lst_push";"htab_set";"htab_get"].
Definition no_fee(f:mlstring):option N:=None.
Definition no_call(f:mlstring)(args:list(exp 64)):option N:=None.
Definition list_quote(p:prog 64):option N:=QdkB.site_quote one_rate QdjN.scan_quote list_open no_fee no_call 60 p.
Lemma no_fee_ok {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_fee f=Some n ->Ybt 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma no_call_ok {F}(root:prog 64)(start:state 64 F):forall f args n,no_call f args=Some n ->returned root start 0 one_rate f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Section Quoted.
Local Opaque QdkB.site_quote QdjN.scan_quote list_open no_fee no_call.
Lemma list_quote_ok {F}(root:prog 64)(start:state 64 F)p n:list_quote p=Some n ->settled root start 0 one_rate p n.
Proof. unfold list_quote;exact(QdkB.YlTs root start 0 one_rate QdjN.scan_quote list_open(QdjN.scan_quote_ok root start)no_fee(no_fee_ok root start)no_call(no_call_ok root start)60 p n). Qed.
End Quoted.
Theorem Ylj3 {F}(e:state 64 F):mapped e ->has_heap e ->code_ready e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->Ycl QdvG.lean_rate e(Yh guestFn_get_code)QdvG.code_fee.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
refine(QdvG.code_call_alive(Yh guestFn_get_code)e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(QTD.YlJr e u bs pl rows n bo arr tx log b msg fe fi M R O Sk Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(QTD.Yor(Yh guestFn_get_code)e e2(proj2 QTD.own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->account_row_facts y.
Local Abbreviation rate:=YKd.
Definition short_ok(p:prog 64):bool:=match list_quote p with Some n=>n<=?(YKd-one_rate)*8|None=>false end&&(floor_ok p&&arena_check YlQj p).
Example short_checked:short_ok balance&&(short_ok nonce&&short_ok code_change)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylj4:one_rate<=YKd.
Proof. vm_compute;discriminate. Qed.
Lemma short_parts p:short_ok p=true ->(exists n,list_quote p=Some n/\n<=(YKd-one_rate)*8) /\floor_ok p=true/\arena_check YlQj p=true.
Proof.
unfold short_ok;intro Ok;apply andb_true_iff in Ok as(Sh&Ok);apply andb_true_iff in Ok as(Fl&Ck);split;[|exact(conj Fl Ck)].
revert Sh;generalize(list_quote p);intros[n|]Sh;[exists n;split;[reflexivity|exact(proj1(N.leb_le _ _)Sh)]|discriminate Sh].
Qed.
Local Opaque list_quote YKd one_rate short_ok arena_check YlQj.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YDl(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(Ylj1 p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlTt asb x one_rate YKd p n b 8(list_quote_ok asb x p n Qq)Ylj4 Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlTa _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlTa _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlTd _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YdS drop s t r ltac:(vm_compute;reflexivity)M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yao _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,YoG;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YRv(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(Yliz c args(Qca.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlTi _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc QdvG.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YRv(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylj3 _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
  Definition row_site(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memeq")then match args with[Var Local _;Var Local _;panLang.Const w]=>if w2n w=?32 then Some QdvG.eq_fee else None|_=>None end else if bool_decide(f=strlit "add_balance_change")then Some YlTY else if bool_decide(f=strlit "add_nonce_change")then Some nonce_fee else if bool_decide(f=strlit "add_code_change")then Some YlTY else if bool_decide(f=strlit "bal_remove_change")then Some drop_fee else if bool_decide(f=strlit "idx_start_account")then Some YlUF else if bool_decide(f=strlit "get_code")then Some QdvG.code_fee else None.
Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(QdvG.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl5q;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact(YlUG asb x) |assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Definition row_open:list mlstring:=[].
Definition row_cost:=QdkB.site_quote YKd QdjN.scan_quote row_open(fun _=>None)row_site 60 asb.
Definition row_fee:N:=Eval vm_compute in match row_cost with Some n=>n|None=>0 end.
Lemma row_cost_ok:QdkB.site_quote YKd QdjN.scan_quote row_open(fun _=>None)row_site 60 asb=Some row_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma no_rows {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->(fun _:mlstring=>@None N)f=Some n ->Ybt 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Local Opaque QdkB.site_quote QdjN.scan_quote YKd row_fee YbX row_site.
Theorem row_settled {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->account_row_facts y) ->settled asb x 0 YKd asb row_fee.
Proof.
intros Mx Facts.
exact(QdkB.YlTs asb x 0 YKd QdjN.scan_quote row_open(QdjN.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx Facts)60 asb row_fee row_cost_ok).
Qed.
End QdvI.
Module QdvJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbd Qak QbU Qcv Qfk Qki QeN QNZ QaW Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJD QdPw QdQ9.
  Definition start_mark(p:prog 64):bool:=match p with Dec key _ _(Dec key2 _ _ _)=>bool_decide(key=strlit "idx") &&bool_decide(key2=strlit "aw")|_=>false end.
Example start_scope:forallb(YaD start_mark YqY)(functions guestAst)=true/\ excludes_site start_mark YqY YbX=true/\ True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example start_merge_cut:forallb(cut_entry merge_mark start_mark YqY)(functions guestAst)=true/\ YfA merge_mark start_mark YqY Yae=true/\ YfA merge_mark start_mark YqY YhQ=false/\ Ye1 merge_mark Yae=[YaY;YaY;YaY;YaY].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example start_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybb q/\excludes_site start_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_marked:start_mark YhQ=true.
Proof. reflexivity. Qed.
Example start_site_marks:merge_mark YaY=true/\start_mark YaY=false/\start_mark Ybb=false.
Proof. repeat split;reflexivity. Qed.
Lemma none_code_start {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_start_cut:forallb(cut_entry Y4B start_mark YqY)(functions guestAst)=true/\ YfA Y4B start_mark YqY sys_body=true/\ YfA Y4B start_mark YqY YhQ=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_start_rest:exists q,Yec=Seq YaY q/\excludes_site start_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_rest_scope:excludes_site start_mark YqY YKn=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YhQ YKn excludes_site.
Lemma no_start {F}(s u:state 64 F)p:code s=Yi ->excludes_site start_mark YqY p=true ->reached p s YhQ u ->False.
Proof. intros C E R;pose proof(YaR _ _(proj1 start_scope)p s _ u C E R)as Bad;rewrite start_marked in Bad;discriminate Bad. Qed.
Lemma start_self {F}(z st:state 64 F):code z=Yi ->reached YhQ z YhQ st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite builder_entry_shape in R0 at 1;destruct(Y7n _ _ _ _ _ _ _ R0)as[(_&E)|(v&V&_&R1)];[exact E|].
exfalso;exact(no_start(set_var(strlit "idx")v z)st YKn C start_rest_scope R1).
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached Yae sys YhQ st ->exists inc b,reached Yae sys YaY inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b YhQ st/\Yj st=Yj b.
Proof.
intros C R;destruct start_merge_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YaY)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t st q(none_code_start _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YhQ in In4,Enter2.
pose proof(start_self c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem sys_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YhQ st ->exists inc b,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b YhQ st/\Yj st=Yj b.
Proof.
intros C R;destruct sys_start_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_start_rest as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t0 st q0(none_code_start _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t st q(none_code_start _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YhQ in In4,Enter2.
pose proof(start_self c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
End QdvJ.
Module QdvK.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Import SiteTracker QdjP QdjQ.
Theorem Ylj5 input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Y8b start sys out en packet bs pl rows n bo arr ->rows_known lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx)))))))))).
Qed.
End QdvK.
Module QdvL.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QNZ QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QNZ QeN Qb6r QvS.
Import SiteTracker QGf QdjP QdjQ QdvJ QrC.
  Lemma more_lchild {F} c p(s:state 64 F)q u:lchild p s q u ->lchild p(Ycw c s)q(Ycw c u).
Proof.
intro H;destruct H.
- apply(l_dec x sh e p(Ycw c s)val);[unfold Ycw;rewrite eval_set_clock;assumption|assumption].
- apply l_seql.
- apply l_seqr;apply YHf;[assumption|discriminate].
- apply l_branch;unfold Ycw;rewrite eval_set_clock;assumption.
- pose proof(l_wbody g p(Ycw c s)w)as G;rewrite YN2 in G by assumption;apply G;[unfold Ycw;rewrite eval_set_clock;assumption|assumption|unfold Ycw;cbn;lia].
- pose proof(l_wnext g p(Ycw c s)w r(Ycw c u))as G;rewrite YN2 in G by assumption;apply G; [unfold Ycw;rewrite eval_set_clock;assumption|assumption|unfold Ycw;cbn;lia|apply YHf;[assumption|match goal with H:_ \/_|-_=>destruct H as[-> | ->];discriminate end]|assumption].
- pose proof H as(? &_&_&T);pose proof(l_handler dst tag key h f args(Ycw c s)body ls rt exn(Ycw c u)sh(more_entry c _ _ _ _ _ _ H))as G;rewrite YN2 in G by exact T.
apply G;[apply(YHf c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption|unfold Ycw;rewrite is_valid_value_set_clock;assumption].
- pose proof H as(? &_&_&T);pose proof(l_cont key sh f args q(Ycw c s)body ls rt val(Ycw c u)(more_entry c _ _ _ _ _ _ H))as G;rewrite YN2 in G by exact T.
apply G;[apply(YHf c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption].
Qed.
Lemma more_lreach {F} c root(start:state 64 F)p s:lreach root start p s ->lreach root(Ycw c start)p(Ycw c s).
Proof. induction 1;[apply lr0|eapply lrs;[eassumption|apply more_lchild;assumption]]. Qed.
Lemma more_rows {F} c g p(s x:state 64 F):rows_from g p s x ->rows_from g p(Ycw c s)(Ycw c x).
Proof.
induction 1 as[|x y r w Rx IH G Nz Ck E O];[apply rows_none|].
refine(rows_next g p _(Ycw c x)_ r w IH _ Nz _ _ O);[unfold Ycw;rewrite eval_set_clock;exact G|unfold Ycw;cbn;lia|].
rewrite YN2 by exact Ck;apply YHf;[exact E|destruct O as[-> | ->];discriminate].
Qed.
Lemma row_facts_clock {F} c(y:state 64 F):account_row_facts(Ycw c y) ->account_row_facts y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve&T&Wk&Sp&Rg).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X,reserve.
split;[exact(YIY reserve(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(Yvh(Ycw c y)y bs tx buf arr msg owns X eq_refl Wk)|split;[exact(YmU(Ycw c y)y msg eq_refl Sp)|exact Rg]]].
Qed.
Definition builder_rows {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->rows_known lower u.
Lemma builder_rows_clock {F} c(s:state 64 F):builder_rows c(Ycw c s) ->builder_rows 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(row_facts_clock c).
refine(H(Ycw c u)(Yg3 c _ _ _ _ R)E(Ycw c hd)(more_rows c _ _ _ _ Rows)w r(Ycw c v)_ Nz _ _ Cont _ q _ _).
- unfold Ycw;rewrite eval_set_clock;exact G.
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;apply YHf;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;exact(more_lreach c _ _ _ _ L).
Qed.
Theorem rows_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(s:S),reached QG.entry_call start Yae sys ->reached Yae sys YhQ s ->builder_rows(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(account_directory out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_rows:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YhQ s ->builder_rows 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(builder_rows_clock 1 z(rows_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At))).
Qed.
End Facts.
End QdvL.
Module QdvM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qaa Qap QN QQ Qay QaL QZ Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qaa Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker Qae Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qac Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN Qaz QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qaq Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qae Qbe.
Import Qaa Qad QbIt Qbe QAT Q23 QdYX QJe Qae QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QQ Qac QJ Qab Qnu QN QaT QaJ Qat QiA QlQ QpZ QaL QZ Qae QM3 Qa0 QVC Qbm QbE QyD QnC Qhf QeC Qad QdH.
Import QcK QAM Qau QlM Qdjv QJe.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qaa Qap QN QQ Qay QaL QZ Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qaa Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker Qae Qad.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qac Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN Qaz QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qaq Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 QiA QlQ QyD QJ QeC Qfo.
Import QaJ Qbm Qa0 Qhl QTD QnC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 QJ QN QT SiteTracker QsI QQJ QQ Qbe.
Import Qr8 QbLm Qat QpZ QbJ2 Qaq Qae QnC QaJ QbE Qaa Qau QZ QaL Qac Qad Qas Qcx Qio Qby Qbi QTD Qba Qpl QcC Qbm Qa0 QaT QdvG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Definition Ylj6 {F}(e:state 64 F)hp base c bytes r:Prop:=Yan e base c(Yo r) /\Yaw r=bytes/\Ybl e hp r.
Definition Ylj7 {F}(e:state 64 F):Prop:=exists hp bs tx mark tcode bcode,Yn e hp/\w2n hp<=w2n Yy/\w2n tx+72<=w2n hp/\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ Yaj bs tx/\FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YE bs)) /\ Ylj6 e hp tx 40 52 mark/\(forall c k,YV mark c k ->YU(YE bs)64 c k) /\ Ylj6 e hp tx 48 32 tcode/\Ylj6 e hp bs 48 32 bcode.
Lemma Ylj8 {F}(s t:state 64 F)hp r:Ybl s hp r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ybl t hp r.
Proof.
intros(R1&R2&R3&R4)M D B;split;[exact R1|split;[exact R2|split;[exact R3|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ R4(N.le_refl _)R2 eq_refl D B(fun b n a _ _=>f_equal(fun m=>m a)M)).
Qed.
Lemma Ylj9 {F}(s t:state 64 F)hp base c bytes r:Ylj6 s hp base c bytes r ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ylj6 t hp base c bytes r.
Proof.
intros((Dm&Cl) &W&R)M D B;split;[split;[now rewrite D|unfold Yl in*;now rewrite M]|split;[exact W|exact(Ylj8 s t hp r R M D B)]].
Qed.
Lemma YljA {F}(s t:state 64 F):Ylj7 s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ylj7 t.
Proof.
intros(hp&bs&tx&mark&tc&bc&H&Cap&Room&Bs&Ts&O&Sk&T1&Aw&T2&T3)M G D B.
exists hp,bs,tx,mark,tc,bc;split;[unfold Yn in*;now rewrite G|split;[exact Cap|split;[exact Room|]]].
split;[now rewrite G|split;[now rewrite G|split;[exact O|split;[now rewrite G|]]]].
split;[exact(Ylj9 s t _ _ _ _ _ T1 M D B)|split;[exact Aw|split;[exact(Ylj9 s t _ _ _ _ _ T2 M D B)|exact(Ylj9 s t _ _ _ _ _ T3 M D B)]]].
Qed.
Theorem YljB {F}(e:state 64 F)bs pl rows n bo arr tx log builder:Ya6 e bs pl rows n bo arr tx log builder ->Yaj bs tx ->FLOOKUP(globals e)(strlit "sk_buf")=Some(ValWord(YE bs)) ->Ylj7 e.
Proof.
intros(hp&old&fresh&H&Al&Cap&_&Room&Bs&Ts&Bl&Tx&_& (Rd&_) &_)O Sk.
destruct(Ybv e tx tx_rows fresh(Build_record_table 40 52 56 8)Tx ltac:(cbn;tauto))as(p1&mark&q1&W1& (S1&B1&_)).
destruct(Ybv e tx tx_rows fresh(Build_record_table 48 32 32 8)Tx ltac:(cbn;tauto))as(p2&tc&q2&W2& (S2&B2&_)).
destruct(Ybv e bs(block_rows++[YaL])old(Build_record_table 48 32 32 32)Bl ltac:(cbn;tauto))as(p3&bc&q3&W3& (S3&B3&_)).
assert(I1:List.In mark(old++fresh))by(apply List.in_or_app;right;rewrite W1;apply List.in_or_app;right;now left).
assert(I2:List.In tc(old++fresh))by(apply List.in_or_app;right;rewrite W2;apply List.in_or_app;right;now left).
assert(I3:List.In bc(old++fresh))by(apply List.in_or_app;left;rewrite W3;apply List.in_or_app;right;now left).
exists hp,bs,tx,mark,tc,bc;split;[exact H|split;[exact Cap|split;[exact Room|split;[exact Bs|split;[exact Ts|split;[exact O|split;[exact Sk|]]]]]]].
split;[exact(conj S1(conj B1(YaQ e hp mark(proj1(Rd mark I1)))))|split;[|split;[exact(conj S2(conj B2(YaQ e hp tc(proj1(Rd tc I2)))))|exact(conj S3(conj B3(YaQ e hp bc(proj1(Rd bc I3)))))]]].
intros c k J;exact(proj2(Rd mark I1)_ _ c k(active_key_region bs pl rows n bo arr tx log builder)J).
Qed.
Theorem YljC {F}(s u:state 64 F)q args b ls rt:mapped s ->Ylj7 s ->lreach getc s q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YGP(set_locals ls(dec_clock u))hp r.
Proof.
intros M(hp&bs&tx&target&tc&bc&H&Cap&Room&Bs&Ts&O&Sk& (Slot&Bt& (Base&Width&Wide&Live)) &Away&_)At Here Enter.
set(buf:=YE bs)in*;pose proof(proj2 O)as Gap;change(YE bs)with buf in Gap.
destruct(YfqU s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
assert(SlotU:Yan u tx 40(Yo target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yl;rewrite Write;[exact Cell|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
destruct(YdG u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcQV(strlit "ts")40) (proj1 Mu)Enter Yfhs eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(YZf u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yn u hp);unfold Yn;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away c n Seg);unfold YD in Cell;unfold YU in Away;lia.
Qed.
Lemma YljD {F}(e u:state 64 F):mapped e ->Ylj7 e ->reached getc e setb u ->set_ok u.
Proof.
intros M R At.
destruct(YlJp getc e u(proj1 M)(proj1 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
exact(YljC e x c args b ls rt M R L Here En).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Local Opaque call_table.
Lemma YljE {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->Ylj7 u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\Ylj6 u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUs.YP1 lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(Ylj8 u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem YljF {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->Ylj7 e) ->Ybs lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(YljA s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(YljE en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(YljA en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(YljE en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem YljG {F}(e:state 64 F):mapped e ->has_heap e ->Ylj7 e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->Ycl lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(YljF getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(YljD e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(Yor getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End QdvM.
Module QdvN.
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
Import QN QT Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbe Qf0 Qab QaQ QQ QJ Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import Qag QQ QJ QN QT Qby QaH QaX Qac QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qbq Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QjR QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ Qag QQ QaX Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QaX.
Import QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qca QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem Qni QSF Qww QAw QaP Qf0 Qa2.
Import Qet Qbq.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QSA QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM Qca QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QSA QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qac Qag.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ Qca QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QkV.
Import Qag Qca Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QjR QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO Qac QdO Qab QaQ QT Qag QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QQ Qac QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QN QT Qac QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QjR QcJI QcJM QdF0 QcJw.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import QxV Qsx QoT Qhj Qem Qet QeQ Qbq Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import Qca SiteTracker Qjy.
Import QJ Qac Qef Qab QaM QjR Qag QT.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCf QdjQ QdjR QdjS QdjT QiA QdjX Qdk8.
Import QjR SiteTracker Qdk9.
Import Qag Qdgs QzV IRPreSettled Qdha.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdvH QdkC QdkD.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YbX.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import QdvH QdvI QdvM.
  Definition YljH {F}(y:state 64 F):Prop:=(exists acc records,row_tables y acc records) /\Ylj7 y/\YDl(globals y).
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YljH y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,row_tables y acc records) /\Ylj7 y/\YDl(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Y8 _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(YlTj z y acc records eq_refl T).
- exact(YljA z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=YKd.
Local Opaque list_quote YKd one_rate short_ok arena_check YlQj.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YDl(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(Ylj1 p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlTt asb x one_rate YKd p n b 8(list_quote_ok asb x p n Qq)Ylj4 Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlTa _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlTa _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlTd _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YdS drop s t r ltac:(vm_compute;reflexivity)M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yao _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,YoG;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YRv(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(Yliz c args(Qca.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlTi _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc QdvG.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YRv(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(YljG _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(QdvG.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl5q;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact(YlUG asb x) |assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque QdkB.site_quote QdjN.scan_quote YKd row_fee YbX row_site.
Theorem YljI {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->YljH y) ->settled asb x 0 YKd asb row_fee.
Proof.
intros Mx Facts.
exact(QdkB.YlTs asb x 0 YKd QdjN.scan_quote row_open(QdjN.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx Facts)60 asb row_fee row_cost_ok).
Qed.
End QdvN.
Module QdvO.
Import QX1 QwX QXx QYL Qhl QYo QaBh QZh Qde Qnj Qha QgV Qkl Qkb QiP QmI Qok Qpi Qpj QoC Qek Qp4 QrA QAp QzI.
Import SiteTracker Qjy.
Import QJ Qaf Qef Qab QaM QT.
Import QaQ ProtectedGlobal Qfu.
Import QlC QaT.
Import Q0l Qpl Qa0 Qbm Qa9 Qat Qayi QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCz QCf QdjR QdjS QdjT QiA QdjX Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qb6p Qaza Qas Qki QeN Qr5 QT QzC Qav8 Qc4X Qc4k Qc4Y Qek Qb8a Qaf QJ Qab QN Qat Qaz QaT Qef QmZ.
Import SiteTracker.
Import QbaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QJ Qaf Qab QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr Qef Qki QED QTG QGx QeN Qas Qfc QYj QBZ QXB QYk.
Import alignment.
Import QXQ QYr QTm QYs QWe Qaz QdO Qkv.
Import Qkb QN QT QJ Qaf Qef QV6 QaT Qa0 QED QeN QaM Qki Qab QXB QGx QsX Qfc QBZ Qe2 QdIo QdQs.
Open Scope N_scope.
Lemma timed_account_calls {F} lower root(s:state 64 F)P:code s=Yi ->YkNW lower root s P(Ysy YLL) ->YkNW lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold Ysy in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yj fin=Yj en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YFJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YVr en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YFJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
Qed.
Import SiteTracker QbaI QdjS QdjP QrA QdVU Qth.
Open Scope N_scope.
  Example writers_checked:checked_frame_control(fun _=>false)account_scan_writer YbX=true.
Proof. vm_compute;reflexivity. Qed.
End QdvO.
Module QdvP.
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
Import QT QN QJ QbY Qai Qdc Qbd QY QG.
Import alignment.
Import QPM QaP QaI QaX QaW QWA QaM Qaq.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qp1 Qh5 Qcx Qas Qe2 QET QaM QG QT QN QJ QbU Qaf Qai Qow QOD QaQ Qha Qef Qcv Qki QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qan Qqh Qai Qaf QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qfk Qab QvP Qh5 Qaf QaM QbF QJ QN QG QUY Qsj QA2 QlT Qyj QC6 QY QGg QFF QaI Qbd QaW QfA Qyp QEL QeN QNZ QaT Qat Q3l QBf Q7s QcJ Qhv Qai Qcv QbU QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qai Qfk Qem QaI QeN Qcl Qcn Qfl QrC Quc QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Quc QdJE QdJC QdJB QdJ8 Qcn Qcl Qej QcR QdQA QdTl QdTm Qdgm.
Import SiteTracker QrC.
Import QdjP QdvJ QdvK QY Qaq Qbd QG QbU Qcv Qfk Qki QeN QNZ QaW Qab Q3l QdJD QdPw QdQ9 Qai QN QT QJ Qaf.
Import Parameters.
Import Qbd QG QY QaW Qan.
Import option.
Import Qas Qt5.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QRu.
Import QX6 SiteTracker QdEe.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 Qp1 QbY QN QT Qaf QJ QaI QdO Qab QaQ QED Qat Qcx QiN Qas QG QY Qa9 Qai QaT QDm Qqh Qbd.
Import Qe2 Qt5 QNq QYJ QUL QdGB QdEf Qhv QY QcJ Qki QdFz Qaq QdF0 QM4 QdQv QdQw QdQu QdQx Q7s Q3l QaW Qbd QatF Qaf Qcv QbU QdSR QdSS QdST QdSV Qab QKV Qcx QdPw QNZ QeN.
Import SiteTracker QrC.
Import Qp1 QED QdQr QdvJ QdjP Qdk9 QdvM QdvN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example wd_start_cut:forallb(cut_entry merge_mark start_mark YqY)(functions guestAst)=true/\ YfA merge_mark start_mark YqY wb=true/\ YfA merge_mark start_mark YqY YhQ=false/\ forallb(fun p=>true)(Ye1 merge_mark wb)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_start_sites:exists n,Ye1 merge_mark wb=List.repeat YaY n.
Proof. exists 4%nat;vm_compute;reflexivity. Qed.
Theorem YljJ {F}(sys st:state 64 F):code sys=Yi ->reached wb sys YhQ st ->exists inc b,reached wb sys YaY inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b YhQ st/\Yj st=Yj b.
Proof.
intros C R;destruct wd_start_cut as(Closed&Root&Bad&_);destruct wd_start_sites as(many&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YaY)as ->by(exact(List.repeat_spec _ _ _ In1)).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t st q(none_code_start _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YhQ in In4,Enter2.
pose proof(start_self c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem YljK input ctxt s0 k high u inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->reached QG.entry_call start wb u ->reached wb u YaY inc ->high+1<=clock inc ->exists s idx w buf pins directory floor bo arr pl rows n nibu cell,reached QG.entry_call start wb s/\reached wb s withdrawal_merge inc/\w2n YG<=w2n cell/\w2n cell+8<=w2n(w_bs w) /\w2n nibu+64<=w2n cell/\ withdrawal_tables inc bo arr idx w/\system_builder_geometry inc(w_bs w)(w_ts w)arr buf floor/\ Ya6 inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yvp inc(w_ts w)pins/\map fst pins=[24;32;48] /\ withdrawal_scan_catalog inc(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\ FLOOKUP(globals inc)YaF=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U0 P0 Seeds Txs At Path Cut.
pose proof(Yas _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkBi start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(Yk7Y bb(strlit "process_withdrawals")Yh8 caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(Yas _ _ _ _(Y8 _ _ _ _ R1))as T5.
destruct(Yk5a input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk5i input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")Yh8 caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached Yh8 caller wb(set_locals ls(dec_clock caller))).
{ unfold YJ in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(Ykya input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(reached_trans _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&Facts).
exists s,idx,w,buf,pins,directory,floor,bo,arr,pl,rows,n,nib,cell.
split;[exact Root|split;[exact To|split;[exact Sw|split;[rewrite Eq;exact Low|split;[exact NibC|exact Facts]]]]].
Qed.
Definition YljL {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YbX first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YbX(dec_clock hd)q y ->YljH y.
Definition YljM {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->YljL lower u.
Lemma YljN {F} c(y:state 64 F):YljH(Ycw c y) ->YljH y.
Proof. intros((acc&records&T) &R&A);split;[exists acc,records;exact(YlTj(Ycw c y)y acc records eq_refl T)|split;[exact(YljA(Ycw c y)y R eq_refl eq_refl eq_refl eq_refl)|exact A]]. Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
End Facts.
End QdvP.
Module QdvQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QcQ QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qdo.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdjP QdvK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Theorem YljO {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price terminal:Ybt C root start body terminal -> (forall s n v r t k,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(body,dec_clock s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YA body(dec_clock s)=Some k ->k+C*room t<=price+C*room s) -> (forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->YdR C s(While g body) (terminal+YA(While g body)+(YA(While g body)+price)*n).
Proof.
intros Pay Back step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(Yaz YA body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Back s n v _ u j Re M H I G Nz K B ltac:(auto)J)as Stay;destruct next as(m&smaller&next);destruct(Yaz YA(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
Lemma YljP {F}(C terminal:N)root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->Ybt C root start body terminal ->(forall st v r t k,rows_from(Y6J i upper)body s st ->mapped st ->has_heap st ->eval st(Y6J i upper)=Some(ValWord v) ->v<>n2w 0 ->clock st<>0 ->evaluate(body,dec_clock st)=(r,t) ->(r=None \/r=Some panSem.Continue) ->source_work YA body(dec_clock st)=Some k ->k+C*room t<=price+C*room st) ->reached root start(While(Y6J i upper)body)s ->mapped s ->has_heap s ->Ya s i(n2w 0) ->Ya s upper bound ->YdR C s(While(Y6J i upper)body)(terminal+YA(While(Y6J i upper)body)+(YA(While(Y6J i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>rows_from(Y6J i upper)body s st/\exists v,Ya st i v/\Ya st upper bound/\n=YeS bound-YeS v).
eapply YWJ;[|apply N.add_le_mono_l,N.mul_le_mono_l,(Ye63 bound)].
refine(YljO C root start(Y6J i upper)body inv price terminal Pay _ _ _ s Re M H(conj(rows_none _ _ _)(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl))))).
{ intros st n v r t k _ Mt Ht(Rows&_);exact(Back st v r t k Rows Mt Ht). }
intros st n v r u Here Map(Rows&idx&Idx&Held0& ->)Test NZ Fuel Run OK.
pose proof(Ye62 _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhI _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhI _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YeS(idx+n2w 1)%w=YeS idx+1).
{ apply(YO9 _ 1(YeS bound));[exact Lt|].
assert(YeS bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YeS bound-YeS(idx+n2w 1)%w);split;[rewrite Step;lia|split;[refine(rows_next _ _ _ _ _ _ _ Rows Test NZ _ Run _);[lia|auto]|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))]].
Qed.
  End QdvQ.
Module QdvR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc Qu6.
Import Qj2 QJ QY QeQ Qao Qbq Qar Qg2 QaP Qm0.
Import Classical.
Import Qsy QKR Qaso QaM QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QCZ QdvN QdvP QdjP.
Local Abbreviation row_fee:=QdvI.row_fee.
Local Abbreviation YKd:=QdkD.YKd.
Definition counted_price m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((account_row_price+YA account_loop+(YA account_loop+row_fee)*m)+tail))))).
Import Qa5g Qwk Qu6 Qbq Qg2 Qdtc.
Lemma loop_arena {F}:@YaCz F account_loop.
Proof. exact(YwS _ YauE account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition YljQ:=Eval vm_compute in counted_price(YDs 24)wd_tail_cost.
Print YljQ.
Local Opaque QdvI.row_fee QdkD.YKd account_row_price.
Theorem builder_paid {F} root(start s:state 64 F):count_at_site root start YLS(strlit "aw") (YDs 24) ->YkMi root start 0 ->reached root start YhQ s ->mapped s ->has_heap s ->YZ s ->YljM 0 s ->YdR YKd s YhQ YljQ.
Proof.
intros Ac Out At M H A Known.
change YljQ with(counted_price(YDs 24)wd_tail_cost);unfold counted_price.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(reached_trans _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ YKd u _ _ _(QdvQ.YljP YKd account_row_price YhQ s u(strlit "i")(strlit "cap")YbX row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri YKd _ _ _ _ YkvJ(Ydr _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(YljI(dec_clock st)Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(reached_trans _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(loop_arena u q None Mu A Eq I)as Aq.
refine(Qhf.Yyv _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkMs root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End QdvR.
Module QdvS.
Import QaX QaCs.
Import Qem QeN QMv QdJH Qfl QbY QdJG QdJI Qhj.
Import ProtectedGlobal Qay QbM.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY Qef.
Import SiteTracker.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM QbT Qsu QtX QBh QE1 Q4b Qbp QhK QfI.
Import Qa3 Qap FrameIterationWork QaH QaP.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qaf Qab QaM QaX QaQ Qat QaCs Qac.
Import QN QT QJ Qem QeN QMv QdJH Qfl.
Import QbY QdJG QdJI Qhj QY FrameIterationWork QG.
Import QQ ProtectedGlobal Qay QbM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Qa9 Qat QT QQ QN Qha Qab QaT QJ Qaf QY.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import Qac.
Import QG QbX QaM.
Import QbT.
  Import Qaso.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QJ Qaf QQ Qac QY QbY Qab Qh5 QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QaT Qat QJ Qef.
Import alignment.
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
Import QN QT QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP.
Import QaZ Qkb Qa9 Qat QaT QaX QJ.
Import Qe0 Qb9h Qwm QWI QdLF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbX QdLK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_code:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdXn QdPP QdLF QdLK QdXk QdXl QdXp QdQz QdR1 QKV Qcx.
  Theorem YljR {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->Yh7 x hp owns bs ts arr old others ->outer_entries x 0 ->YbZ merge_program x union_code(union_allowance inner_limit).
Proof.
intros M At T Empty;pose proof(YN _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(reached_trans _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Yki9 x union_code u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkiD x u L)|].
assert(Ns:YkiE site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|(y&Ry&_&Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(reached_trans _ _ _ _ _ _ Ry Re)Ev)as(n& -> &Le).
destruct(Qe0.lreach_first _ _ _ _ Lw)as[(-> &_)|(p6&u6&E6&_)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite<-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as<-;reflexivity end.
Qed.
Definition YljS:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)0.
Lemma YljT:priced_merge(union_allowance inner_limit)0=YljS.
Proof. vm_compute;reflexivity. Qed.
Print YljS.
Theorem YljU {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya6 x bs pl rows n bo arr tx log builder ->Ypx x ->QbT.Ybq x merge_program YljS.
Proof.
intros M A Tables Empty.
destruct(Ykym x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(Ykyt initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
rewrite<-YljT.
exact(priced_merge_work x(union_allowance inner_limit)0(path_mapped _ _ _ _ M A) (YljR initial x hp _ bs tx _ old fresh M A Top Zero)Zero).
Qed.
End QdvS.
Module QdvT.
Import QX1 QwX QXx QYL Qhl QYo QaBh QZh Qde Qnj Qai Qha QgV Qcv QY Qkl Qkb QiP QmI Qok Qpi Qpj QoC Qek Qp4 QrA QAp QzI.
Import SiteTracker Qjy.
Import QJ Qaf Qac Qev Qef Qab QaM Qag QT QU.
Import QaQ ProtectedGlobal Qfu.
Import QcC QlC QaT.
Import Q0l QcF Qpl QSw Qa0 Qbm QaL QZ Qa9 Qat Qae QQ Qayi QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCz QCf QdjR QdjS QdjT QiA QdjX Qaz.
Import Qc4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qc4c QVC Qb6p Qaza Qh0 Qev Qas Qki QeN Qr5 QZ QT Qag Qc4Z Qb7s Qc4b QU Qan Qah QzC Qav8 Qc4X Qc4k Qc4Y Qc4W QdG QQ Qc1 Qac Qai Qek Qb8a Qaf QJ QaU Qab QcTg Qaww QY Qat QG Qaz QaT QfA Qcv QbU Qae QOQ Qef QmZ.
Import SiteTracker.
Import QbaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 QaL Qae Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab Qac QU QT Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7 Qai Qan Qc1 Qah QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QW7 QWX Qc7 QWr QU5 QUP Qev Qef QbU Qcv Qki QED Qai Qag QTG QGx QeN QYq Qas QTW QYj QBZ QXB QKV QYk.
Import alignment.
Import Qx6 QXQ QYr QTm QYs QOQ QcF QcC QWe Qaz QdO Qgq QiL QeH Qkv.
Import Qkb QT QJ Qaf QU QY QZ QarJ QaL Qas9 QKV Qef QV6 QaT Qa0 QED Qag QeN QaM Qki Qcv Qab QXB QGx QBZ Qgj Qe2 QdIo QdQs.
Open Scope N_scope.
Import SiteTracker QbaI QdG Qh0 QaU QdvM QdjS QdjP QCe QrA QdVU Qth QUP.
Import Qc4a Qev QdvO QdvN QdkE.
Open Scope N_scope.
  Definition wd_indexed_facts {F}(y:state 64 F):Prop:=YljH y/\index_site y.
Theorem YljV input ctxt s0 k body en b first hd w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first ->Yj first=Yj b ->rows_from outer_guard YbX first hd ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->forall wg r0 v0,eval hd outer_guard=Some(ValWord wg) ->wg<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r0,v0) ->(r0=None \/r0=Some panSem.Continue) ->lower<=clock v0 ->forall q y,lreach YbX(dec_clock hd)q y ->wd_indexed_facts y.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Rows Group Pin Catalog NibFloor SpongeFloor wg r0 v0 Gg Nzg Ckg Evg Contg Late qz yz Lb.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YN _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Writers:forall x,reached Ybb b YbX x ->Q(Yj x) ->YkNW lower YbX x Q(Ysy YLL)).
{ intros x It Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ykyb input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
refine(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
assert(Step:forall x out r,reached Ybb b YbX x ->evaluate(YbX,x)=(r,out) ->YXt r ->lower<=clock out ->Q(Yj x) ->Q(Yj out)).
{ intros x out r It Body Good Time Init;pose proof(YN _ _ Cb _ _ It)as Cx.
exact(checked_timed_frame lower YbX x Q Cx(fun _=>false)account_scan_writer(timed_account_calls lower _ x Q Cx(Writers x It Init))ltac:(intros q0 X;discriminate X)YbX writers_checked x out r(reached_root _ _)Body Good Time Init). }
set(scan_loop:=While outer_guard YbX)in*.
assert(Prefix:forall a c,rows_from a c first hd ->lower<=clock hd ->a=outer_guard ->c=YbX ->Q(Yj hd) /\reached scan_loop first scan_loop hd).
{ clear Rows Gg Ckg Evg Late Lb;intros a c Rs;induction Rs as[|x y' r w1 Rs IH G Nz Ck B1 Cont];intros Cut -> ->;[exact(conj Start(reached_root _ _))|].
pose proof(evaluate_clock _ _ _ _ B1)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
destruct(IH ltac:(lia)eq_refl eq_refl)as(Ix&Rx).
assert(It:reached scan_loop first YbX(dec_clock x))by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
split;[|eapply reached_child;[exact Rx|exact(while_next_run _ _ _ _ _ _ G Nz Ck B1 Cont)]].
exact(Step(dec_clock x)y' r(reached_trans _ _ _ _ _ _ Here It)B1 ltac:(destruct Cont as[-> | ->];exact Logic.I)Cut Ix). }
pose proof(evaluate_clock _ _ _ _ Evg)as Tick;change(clock(dec_clock hd))with(clock hd-1)in Tick.
destruct(Prefix _ _ Rows ltac:(lia)eq_refl eq_refl)as(Ih&Rh).
set(x:=dec_clock hd)in*.
assert(It:reached scan_loop first YbX x)by(eapply reached_child;[exact Rh|exact(while_body_run _ _ _ _ Gg Nzg Ckg)]).
pose proof(reached_trans _ _ _ _ _ _ Here It)as Ax.
pose proof(YN _ _ Cb _ _ Ax)as Cx.
assert(TimeAll:forall p u,reached YbX x p u ->lower<=clock(snd(evaluate(p,u)))).
{ intros p u R;pose proof(YaP _ _ _ _ R)as T;rewrite Evg in T;cbn[snd]in T;lia. }
pose proof(timed_account_calls lower _ x Q Cx(Writers x Ax Ih))as Timed.
assert(Calls:YlE YbX x Q account_scan_writer).
{ intros site caller f args cmd ls rt At0 Call Allowed Enter z v Run Prev.
pose proof(YeF YbX x site caller f args cmd ls rt(Y8 _ _ _ _ At0)Call Enter)as In0.
destruct Enter as(vs&_&Look&_);rewrite(Ydb _ _ _ _ Cx At0)in Look.
pose proof(TimeAll _ _ In0)as T;rewrite Run in T;cbn[snd]in T.
exact(Timed f vs cmd ls rt Allowed Look _ z v In0 Run T Prev). }
assert(Qy:Q(Yj yz)).
{ destruct(YgUB YbX x Q Cx(fun _=>false)account_scan_writer Calls(fun p Bad=>ltac:(discriminate Bad))writers_checked Ih qz yz Lb)as[(Py&_)|(p' &y' &Bad&_)];[exact Py|discriminate Bad]. }
pose proof(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ Ax(Y8 _ _ _ _ Lb)))as Ay.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ ToMerge Ay))as My.
destruct Qy as(Gy&_&_&_&Catalogy).
change(Ya6 yz bs pl rows n bo arr tx log builder)in Gy.
destruct(withdrawal_scan_catalog_frame(Yj yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hp&segments&records&zones&Dir&_).
split;[split;[|split]|].
- destruct Dir as(_&Acc&_&_&Index&Lists).
assert(Ix:YTJ yz hp directory segments records).
{ destruct Index as[Empty|(Owned&Rws)];[left;exact Empty|right;split;[exact Owned|]].
refine(YbnW yz directory _ _ _ _ Rws).
intros v Fv;exact(Fv yz(fun _ _ _ _ _=>eq_refl)). }
exists directory,records;split;[exact Acc|split;[exact(Yl6H yz hp directory _ _ My Ix)|split]].
+destruct Ix as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Rws)];[left;exact Empty|exact(YbnU yz directory hp 20 24 _ _ Owned Rws)].
+intros ad Rad k1.
destruct(catalog_lists _ _ _ _ _ Lists ad Rad k1)as(l&data&used&cap&Fld&Vec&Used&_&_&_&Before1&Span&_).
exists l,used;split;[exact Fld|exists data,cap;exact(conj Vec(conj Used(conj Before1 Span)))].
- destruct(YIt input ctxt s0 k body _ yz D Root(reached_trans _ _ _ _ _ _ At Ay))as(bs' &Name&Key).
pose proof Gy as(hq&_&_&_&_&_&_&_&BsU&_).
change(FLOOKUP(globals yz)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(YljB yz bs pl rows n bo arr tx log builder Gy(conj KeyLow KeyEnd)Key).
- destruct Gy as(hq&_&_&Hq&Al&_);exact(ex_intro _ hq(conj Hq Al)).
- destruct(withdrawal_scan_catalog_frame(Yj yz)yz bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId yz))Catalogy)as(hr&sg&rc&zn&Dr&_&Ix&_).
destruct Gy as(hq&old1&fresh1&Hq&_&_&_&_&_&_&Bl1&Tx1&_&Gr1&_).
destruct(Ix hq old1 fresh1 Hq Bl1 Tx1 Gr1)as(r1&Nm1&Sz1&_&Rd1&_&Ap1&_).
assert(Ky:FLOOKUP(globals yz)Ybm=Some(ValWord buf)).
{ assert(KBb:FLOOKUP(globals b)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj b))Ybm=Some(ValWord buf));rewrite B0;exact KB).
rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ Cb account_scan_key_scope(reached_trans _ _ _ _ _ _ Ax(Y8 _ _ _ _ Lb))));exact KBb. }
exists hq,r1,buf;split;[exact Hq|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm1|split;[exact Sz1|split;[exact Rd1|]]]]]].
intros c0 n0 Seg;apply or_comm;exact(Ap1 buf 64 c0 n0(conj eq_refl eq_refl)Seg).
Qed.
End QdvT.
Module QdvU.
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
Import QT QN QJ QbY Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ Qaf Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh Qaf QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 Qaf QaM QbF QJ QN QG QUY Qsj QA2 QlT Qyj QC6 Qaw QY QGg QFF QaI QfA Qyp QeN QNZ QaT Qat Q3l QBf Q7s QcJ Qhv QbL QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qem QaI QbL QeN Qcl Qcn Qfl QrC Quc QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Quc QdJE QdJC QdJB QdJ8 Qcn Qcl Qej QcR QdQA QdTl QdTm Qdgm.
Import SiteTracker QrC.
Import QdjP QdvK QdvL QY QG QeN QNZ Qab Q3l QdJD QdPw QdQ9 QN QT QJ Qaf.
Import Parameters.
Import QG QY Qaw.
Import option.
Import Qas Qt5.
Import alist.
Import ffi.
Import QKL.
Import QXL.
Import QX6 SiteTracker QdEe.
Import QYm.
Import QNq QM4 QYB QfA QYO QT4 QbY QN QT Qaf QJ QaI QdO Qab QaQ QED Qat QiN Qas QG QY Qa9 QaT QDm Qqh.
Import Qt5 QNq QYJ QUL QdGB QdEf Qhv QY QcJ QdFz QdF0 QM4 QdQv QdQw QdQu QdQx Q7s Q3l Qaf QdSR QdSS QdST QdSV Qab QKV QdPw QNZ QeN.
Import SiteTracker QrC.
Import QED QdQr QdvL QdjP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Import QdvP QdkE QdvT.
  Definition wd_indexed_known {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YbX first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YbX(dec_clock hd)q y ->wd_indexed_facts y.
Definition wd_indexed_builder {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->wd_indexed_known lower u.
Lemma wd_indexed_facts_clock {F} c(y:state 64 F):wd_indexed_facts(Ycw c y) ->wd_indexed_facts y.
Proof. intros(A&B);exact(conj(YljN c y A)(index_site_clock c y B)). Qed.
Lemma wd_indexed_clock {F} c(s:state 64 F):wd_indexed_builder c(Ycw c s) ->wd_indexed_builder 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(wd_indexed_facts_clock c).
refine(H(Ycw c u)(Yg3 c _ _ _ _ R)E(Ycw c hd)(more_rows c _ _ _ _ Rows)w r(Ycw c v)_ Nz _ _ Cont _ q _ _).
- unfold Ycw;rewrite eval_set_clock;exact G.
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;apply YHf;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;exact(more_lreach c _ _ _ _ L).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YljW:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)wb sys ->reached wb sys YhQ s ->wd_indexed_builder 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R1;pose proof(Yg3 2 _ _ _ _ At)as R2.
apply(wd_indexed_clock 2 s);change(Ycw 2(set_clock k s0))with(set_clock(k+2)s0)in R1.
set(sys1:=Ycw 2 sys)in*;set(s1:=Ycw 2 s)in*.
intros fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:2<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
destruct(YljJ sys1 s1(YN _ _(proj1 M)_ _ R1)R2)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YljK input ctxt s0(k+2)(0+1)sys1 inc D U1 P1 Seeds Txs R1 Route ltac:(lia))as(body&idx&w&buf&pins&directory&floor&bo&arr&pl&rows&n&nib&cell&Rb&To&Low&Sp&NibC&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
exact(YljV input ctxt s0(k+2)body inc b fh hd w pl rows n bo arr idx buf cell pins nib(0+1)directory floor D Rb To W KB Arr Al Hi Low Sp Nib NibC Off U1 P1 Build Frame Visit Entry Rs Group Pin Catalog NibFloor SpongeFloor ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End Facts.
End QdvU.
Module QdvV.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QQ QdH QFO QGW QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QU QQ QJ Qab Qnu QN QaT QaJ Qat QiA QlQ QZ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QaD Qau QlM Qdjv QJe.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QQ QdH QFO QGW QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcz Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 QiA QlQ QyD QJ QeC Qfo.
Import QaJ QaD Qhl QTD QnC.
  Definition lean_rate:N:=1600000000000.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition call_plan:list(mlstring*list rng):=[(strlit "sk_make",[top;top]);(strlit "ws_get_code",[top])].
Definition call_table:list YbJ:=fold_live lean_rate(op_rows decoder_rows)op_loops[]200 call_plan[set_only_row].
Definition part_walk p:option N:=lwalk lean_rate(op_rows decoder_rows)op_loops[]call_table 200[]p.
Definition eq_walk:option N:=option_map fst(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YA getc+(eq_fee+((1+(if1_fee+ (YA(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUs.get_60+ (1+(if2_fee+(1+((YA block_get+(QdUs.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbJ:=(strlit "get_code",([top;top],code_fee)).
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yak e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.YgW s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(QgJ.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QC5.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Qb3.Yai;right;split;reflexivity).
assert(In0:YD fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qaz5.YeVW en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUs.YP1 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Lemma low_set_row {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->Ybs lean_rate root start set_only_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd set_only_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok s At)as(hp&r&Rd).
refine(QM3.YkbU lean_rate s hp r _ ltac:(vm_compute;discriminate)Rd H _).
rewrite Lo;reflexivity.
Qed.
Lemma call_table_hold {F}(root:prog 64)(start:state 64 F):(forall u,reached root start setb u ->set_ok u) ->List.Forall(Ybs lean_rate root start)call_table.
Proof.
intro Sets;unfold call_table;apply fold_live_ok;[exact(op_rows_hold root start decoder_rows(decoder_given root start))|apply op_loops_hold|constructor|].
constructor;[exact(low_set_row root start Sets)|constructor].
Qed.
Local Opaque call_table.
Theorem code_call_alive {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Import IRPreSettled.
Local Opaque op_rows.
  Lemma memeq_three {F}(root:prog 64)(start:state 64 F)a b w:w2n w=32 ->returned root start 0 lean_rate(strlit "memeq")[Var Local a;Var Local b;panLang.Const w]eq_fee.
Proof.
intros Wd s body ls rt z v j R M H En B J.
assert(w=n2w 32)as ->by(rewrite<-Wd,n2w_w2n;reflexivity).
pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Tq:exists ret,op_rows decoder_rows(strlit "memeq")[top;top;(32,32)]=Some(eq_fee,ret)).
{ pose proof parts_checked as K;apply andb_true_iff in K as(K&_);apply same_as_eq in K;unfold eq_walk in K.
destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|];[|discriminate K];cbn in K;injection K as ->;exists ret;reflexivity. }
destruct Tq as(ret&Tq).
assert(Le:j<=eq_fee).
{ refine(proj1(YEH root start(op_rows decoder_rows)(op_rows_hold root start decoder_rows(decoder_given root start))(strlit "memeq")_ eq_fee ret _ vs body ls rt s[]_ z j _ R M(knows_none _ s)eq_refl V L B _ J));[|discriminate].
exact Tq. }
assert(body=Yh guestFn_memeq)as ->.
{ assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "memeq"))=Some(Yh guestFn_memeq))by(vm_compute;reflexivity).
unfold lookup_code in L;destruct(FLOOKUP Yi(strlit "memeq"))as[[ps[b0 r0]]|];[|discriminate L];cbn in D;injection D as ->.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- _ _;reflexivity. }
destruct(YdS(Yh guestFn_memeq)(set_locals ls(dec_clock s))z _ ltac:(vm_compute;reflexivity)M H B eq_refl)as(Rz&Hz).
split;[change(room(set_locals ls(dec_clock s)))with(room s)in Rz;nia|exact Hz].
Qed.
End QdvV.
Module QdvW.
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
Import QN QT Qa7 QmZ QQ Qae Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ Qag.
Import list.
Import QN QT Qbe Qf0 Qab QaQ QQ Qae QJ Qef.
Import panSem.
Import QeN Qav QbX QJ QaX QQ Qay QT QN QdH QaP Qae Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import Qag QQ QJ QN QT Qby QaH QaX Qae QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qbq Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QjR QiP.
Import QNI QKL Qas QQf Qav Qat Qby QN QT QJ Qag QQ QaX Qae QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QaX.
Import QNI QYN Qb1F QQ QaH Qgk QJ Qab QfF QN Qae Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qca QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem Qni QSF Qww QAw QaP Qf0 Qa2.
Import Qet Qbq.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7 Qvr.
Import Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QSA QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 Q8e QRk Q3y QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM Qca QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import QSA QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qae QbRy Qag.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ Qca QCJ Qcs QzL QbLt QcZX QcZY Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QkV.
Import Qag Qca Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QnG Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qoz Qpn QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QjR QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT Qag QQ QJ QN QED Qat QiN Qas Qae QaT Qav QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QQ QbY Qae Qav Qh5.
Import QY9 QcqI QaX.
Import QaYw.
Import Qc3m.
Import QaZc QaYF.
Import Qc3c QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qav Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QN QT QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat Qae QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QjR QcJI QcJM QdF0 QcJw Qae.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import QxV Qsx QoT Qhj Qem Qet QeQ Qbq Qg2 Qav.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import Qca SiteTracker Qjy.
Import QJ Qef Qab QaM QjR Qag QT.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat Qae QQ Qb6I QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCf QdjQ QdjR QdjS QdjT QiA QdjX Qdk8.
Import QjR Qav SiteTracker Qdk9.
Import Qag Qdgs QzV IRPreSettled Qdha.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdvH QdkC QdkE Qdlx Qdly.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
  Local Abbreviation asb:=YbX.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Definition one_rate:N:=800000000000.
Definition list_open:=List.map strlit["bal_ensure_account";"lst_push";"htab_set";"htab_get"].
Definition no_fee(f:mlstring):option N:=None.
Definition no_call(f:mlstring)(args:list(exp 64)):option N:=None.
Definition list_quote(p:prog 64):option N:=QdkB.site_quote one_rate QdjN.scan_quote list_open no_fee no_call 60 p.
Lemma no_fee_ok {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->no_fee f=Some n ->Ybt 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Lemma no_call_ok {F}(root:prog 64)(start:state 64 F):forall f args n,no_call f args=Some n ->returned root start 0 one_rate f args n.
Proof. intros f args n Q;discriminate Q. Qed.
Section Quoted.
Local Opaque QdkB.site_quote QdjN.scan_quote list_open no_fee no_call.
Lemma list_quote_ok {F}(root:prog 64)(start:state 64 F)p n:list_quote p=Some n ->settled root start 0 one_rate p n.
Proof. unfold list_quote;exact(QdkB.YlTs root start 0 one_rate QdjN.scan_quote list_open(QdjN.scan_quote_ok root start)no_fee(no_fee_ok root start)no_call(no_call_ok root start)60 p n). Qed.
End Quoted.
Theorem YljX {F}(e:state 64 F):mapped e ->has_heap e ->code_ready e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->Ycl QdvV.lean_rate e(Yh guestFn_get_code)QdvV.code_fee.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R&O&Sk)(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
refine(QdvV.code_call_alive(Yh guestFn_get_code)e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(QTD.YlJr e u bs pl rows n bo arr tx log b msg fe fi M R O Sk Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(QTD.Yor(Yh guestFn_get_code)e e2(proj2 QTD.own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
Lemma YljY {F}(s t:state 64 F):index_site s ->globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->index_site t.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap)G Me D B;exists hp,r,buf;unfold Yn in*;rewrite G.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(Qb6I.Yeuz s t Me D B hp r Rd).
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Local Abbreviation mark_of p:=(fun q:prog 64=>QSs.Yj2 q p).
Definition start_users:=Eval vm_compute in users(strlit "idx_start_account").
Example start_closed:forallb(YaD(mark_of startb)(Ylit start_users))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_scope:excludes_site(mark_of startb)(fun g=>bool_decide(g=strlit "idx_start_account")||Ylit start_users g)asb=true.
Proof. vm_compute;reflexivity. Qed.
Example start_own:QTD.YJ1 startb=true/\QSs.Yj2 startb startb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->account_row_facts y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Local Abbreviation rate:=least_rate.
Definition short_ok(p:prog 64):bool:=match list_quote p with Some n=>n<=?(least_rate-one_rate)*8|None=>false end&&(floor_ok p&&arena_check YlQj p).
Example short_checked:short_ok balance&&(short_ok nonce&&short_ok code_change)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YljZ:one_rate<=least_rate.
Proof. vm_compute;discriminate. Qed.
Lemma short_parts p:short_ok p=true ->(exists n,list_quote p=Some n/\n<=(least_rate-one_rate)*8) /\floor_ok p=true/\arena_check YlQj p=true.
Proof.
unfold short_ok;intro Ok;apply andb_true_iff in Ok as(Sh&Ok);apply andb_true_iff in Ok as(Fl&Ck);split;[|exact(conj Fl Ck)].
revert Sh;generalize(list_quote p);intros[n|]Sh;[exists n;split;[reflexivity|exact(proj1(N.leb_le _ _)Sh)]|discriminate Sh].
Qed.
Local Opaque list_quote least_rate one_rate short_ok arena_check YlQj.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YDl(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(Ylj1 p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlTt asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)YljZ Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlTa _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlTa _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlTd _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YdS drop s t r ltac:(vm_compute;reflexivity)M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yao _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,YoG;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YRv(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(Yliz c args(Qca.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlTi _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc QdvV.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YRv(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state x Mx Facts c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(YljX _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Lemma start_row:settled asb x 0 rate startb hit_fee.
Proof.
apply(YlVV asb x least_rate(N.le_refl _));intros s R.
destruct(YRv(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(YljY z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Definition row_site(f:mlstring)(args:list(exp 64)):option N:=if bool_decide(f=strlit "memeq")then match args with[Var Local _;Var Local _;panLang.Const w]=>if w2n w=?32 then Some QdvV.eq_fee else None|_=>None end else if bool_decide(f=strlit "add_balance_change")then Some YlTY else if bool_decide(f=strlit "add_nonce_change")then Some nonce_fee else if bool_decide(f=strlit "add_code_change")then Some YlTY else if bool_decide(f=strlit "bal_remove_change")then Some drop_fee else if bool_decide(f=strlit "idx_start_account")then Some hit_fee else if bool_decide(f=strlit "get_code")then Some QdvV.code_fee else None.
Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(QdvV.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl5q;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Definition row_open:list mlstring:=[].
Definition row_cost:=QdkB.site_quote least_rate QdjN.scan_quote row_open(fun _=>None)row_site 60 asb.
Definition row_fee:N:=Eval vm_compute in match row_cost with Some n=>n|None=>0 end.
Lemma row_cost_ok:QdkB.site_quote least_rate QdjN.scan_quote row_open(fun _=>None)row_site 60 asb=Some row_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma no_rows {F}(root:prog 64)(start:state 64 F):forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->(fun _:mlstring=>@None N)f=Some n ->Ybt 0 root start body n.
Proof. intros f ps body rt n _ _ Q;discriminate Q. Qed.
Local Opaque QdkB.site_quote QdjN.scan_quote least_rate row_fee YbX row_site.
Theorem Ylja {F}(x:state 64 F):mapped x ->(forall q y,lreach asb x q y ->indexed_row_facts y) ->settled asb x 0 least_rate asb row_fee.
Proof.
intros Mx Facts.
exact(QdkB.YlTs asb x 0 least_rate QdjN.scan_quote row_open(QdjN.scan_quote_ok asb x)(fun _=>None)(no_rows asb x)row_site(row_site_ok x Mx(fun q y L=>proj1(Facts q y L))(fun q y L=>proj2(Facts q y L)))60 asb row_fee row_cost_ok).
Qed.
Lemma Yljb {F}(x:state 64 F)C:least_rate<=C ->mapped x ->(forall q y,lreach asb x q y ->indexed_row_facts y) ->settled asb x 0 C asb row_fee.
Proof.
intros Le Mx Facts.
pose proof(raise_rate asb x least_rate C asb row_fee 0(Ylja x Mx Facts)(Yl4C asb QCZ.YkvJ)Le)as Z.
rewrite N.mul_0_r,N.sub_0_r in Z;exact Z.
Qed.
Print row_fee.
End QdvW.
Module QdvX.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QQ QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM Qdjv QJe.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QAZ QfW Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg QlB.
Import Qsp QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjs Qdjt QM3 QlM.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 QiA QlQ QyD QJ QeC Qfo.
Import Qhl QTD QnC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 QJ QN QT SiteTracker QsI QQJ QQ Qbe.
Import Qat QbJ2 QnC Qas Qby Qbi QTD QaT QdvM QdvV.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Local Opaque call_table.
Lemma Yljc {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->Ylj7 u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(hp&bs&tx&mark&tc&bc&Hp&Cap&_&Bs&Ts&_&_&_&_&T2&T3)Kk En.
assert(Sel:exists base target,FLOOKUP(globals u)k=Some(ValWord base) /\Ylj6 u hp base 48 32 target)by(destruct Kk as[->| ->];[exists tx,tc|exists bs,bc];(split;assumption)).
destruct Sel as(base&target&Gk& ((_&Cl) &Wd&Rd)).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
rewrite Cl in Cell;injection Cell as<-.
set(en:=set_locals ls(dec_clock u)).
refine(QdUs.YP1 lean_rate en hp target _(H:has_heap en)).
split;[exact M|split;[exact T|split;[exact Hp|split;[exact Cap|exact(Ylj8 u en hp target Rd eq_refl eq_refl eq_refl)]]]].
Qed.
Theorem Yljd {F}(root:prog 64)(start:state 64 F): (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->Ylj7 e) ->Ybs lean_rate root start code_row.
Proof.
intros Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start decoder_rows(decoder_given root start))as Ts.
pose proof(call_table_hold root start Sets)as Rs.
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(List.Forall_nil _)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows decoder_rows(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows decoder_rows(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows decoder_rows)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(YljA s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(Yljc en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(YljA en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(Yljc en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
Theorem Ylje {F}(e:state 64 F):mapped e ->has_heap e ->Ylj7 e -> (exists c a:word 64,locals e=FEMPTY|++ZIP(MAP fst[(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],[ValWord c;ValWord a])) ->Ycl lean_rate e getc code_fee.
Proof.
intros M H R(c&a&Lo).
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
refine(Yljd getc e _ _ _ _ _ D0 e[ValWord c;ValWord a](reached_root _ _)M H Lo eq_refl _).
- intros u Au;exact(YljD e u M R Au).
- intros e2 Ae.
assert(e2=e)as ->by exact(Yor getc e e2(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 M)Ae).
exact R.
- constructor;[apply top_ranged|constructor;[apply top_ranged|constructor]].
Qed.
End QdvX.
Module QdvY.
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
Import QN QT Qa7 QmZ QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ Qac Qag.
Import list.
Import QN QT Qbe Qf0 Qab QaQ QQ QJ Qef.
Import panSem.
Import QeN QbX QJ QaX QQ Qay QT QN QdH QaP Qab QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import Qag QQ QJ QN QT Qby QaH QaX Qac QaT QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import alist.
Import Qca QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qbq Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QjR QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ Qag QQ QaX Qac QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QbX QaX.
Import QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qay Qby QiB QcYc QcYd QT QQ QaH Qac QJ Qab QN.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qca QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem Qni QSF Qww QAw QaP Qf0 Qa2.
Import Qet Qbq.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN QQ Qay Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7 Qvr.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G Qbq.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QSA QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM Qca QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaH QJ Qa3 Qay QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QSA QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 Qbq QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qac Qag.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ Qca QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QkV.
Import Qag Qca Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab Qac QfW Qfp Ql5 QfY Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QnG Qgr Qsm Qgs QoX QmN QS7.
Import QtW.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QjR QiP.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO Qac QdO Qab QaQ QT Qag QQ QJ QN QED Qat QiN Qas QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QJ QN QT QQ Qac QbY Qh5.
Import QY9 QcqI QaX.
Import QaZc QaYF.
Import QQb.
Import Qa9.
Import QcK QaQ QED QbQS Qdc Qlc Qot QaoD QdO Qqh QJ Qab QQ QN QT Qac QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA Qag QdEe QdF0 QdFw.
Import QdG0 QdBz Qot Qat.
Import QaP QeQ QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat QjR QcJI QcJM QdF0 QcJw.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS.
Import QxV Qsx QoT Qhj Qem Qet QeQ Qbq Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Qm0 Qbe Qf0.
Import QN QgM QZ7.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh Qnj Qha QgV Qkb QiP.
Import Qca SiteTracker Qjy.
Import QJ Qac Qef Qab QaM QjR Qag QT.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw Qa9 Qat QQ QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Import QdO QCf QdjQ QdjR QdjS QdjT QiA QdjX Qdk8.
Import QjR SiteTracker Qdk9.
Import Qag Qdgs QzV IRPreSettled Qdha.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdvH QdkC Qdlx.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Local Abbreviation asb:=YbX.
Local Abbreviation balance:=(Yh guestFn_add_balance_change).
Local Abbreviation nonce:=(Yh guestFn_add_nonce_change).
Local Abbreviation code_change:=(Yh guestFn_add_code_change).
Local Abbreviation drop:=(Yh guestFn_bal_remove_change).
Local Abbreviation getc:=(Yh guestFn_get_code).
Import QdvH QdvW QdvM QdvN QdkE Qdlx Qdly QdvX.
  Section Row.
Context {F:Type}(x:state 64 F).
Hypothesis Mx:mapped x.
Hypothesis Facts:forall q y,lreach asb x q y ->YljH y.
Hypothesis Sites:forall q y,lreach asb x q y ->index_site y.
Lemma site_state c z ls:lreach asb x c z ->let y:=set_locals ls(dec_clock z)in mapped z/\mapped y/\(exists acc records,row_tables y acc records) /\Ylj7 y/\YDl(globals y).
Proof.
intros L y;pose proof(path_mapped _ _ _ _ Mx(Y8 _ _ _ _ L))as Mz;destruct(Facts c z L)as((acc&records&T) &Cr&Al).
split;[exact Mz|split;[exact Mz|split;[|split]]].
- exists acc,records;exact(YlTj z y acc records eq_refl T).
- exact(YljA z y Cr eq_refl eq_refl eq_refl eq_refl).
- exact Al.
Qed.
Local Abbreviation rate:=least_rate.
Local Opaque list_quote least_rate one_rate short_ok arena_check YlQj.
Lemma change_settled p b:short_ok p=true ->(forall s,reached asb x p s ->YDl(globals s) /\calm s p b) ->settled asb x 0 rate p b.
Proof.
intros Ok Q;destruct(short_parts p Ok)as((n&Qq&Sh) &Fl&Ck).
assert(Gap:forall s t r,reached asb x p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s).
{ intros s t r R M H E S;exact(Ylj1 p Ck Fl s t r M H(proj1(Q s R))E S). }
exact(YlTt asb x one_rate least_rate p n b 8(list_quote_ok asb x p n Qq)YljZ Sh Gap(fun s R=>proj2(Q s R))).
Qed.
Lemma balance_row:settled asb x 0 rate balance YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_balance_change")balance _ x s balance_closed balance_scope(proj1 balance_own)(proj2 balance_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite balance_exact.
intros M H;refine(YlTa _ BalanceList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma code_row_settled:settled asb x 0 rate code_change YlTY.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(_&Sk).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_code_change")code_change _ x s code_closed code_scope(proj1 code_own)(proj2 code_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3 as[|? v4 ? vs4 S4 Sh4];subst;inversion Sh4;subst.
destruct a as[[a]| |];try discriminate S1;destruct i as[[i]| |];try discriminate S2.
rewrite code_exact.
intros M H;refine(YlTa _ CodeList _ records acc a i M H Acc Ra Ou Li _ _ _ _ _ M H).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- intros u Mu;by_quote.
Qed.
Lemma nonce_row:settled asb x 0 rate nonce nonce_fee.
Proof.
pose proof short_checked as Sk;apply andb_true_iff in Sk as(_&Sk);apply andb_true_iff in Sk as(Sk&_).
apply(change_settled _ _ Sk);intros s R.
destruct(YRv(strlit "add_nonce_change")nonce _ x s nonce_closed nonce_scope(proj1 nonce_own)(proj2 nonce_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
split;[exact Al|].
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? i ? vs2 S2 Sh2];subst;inversion Sh2 as[|? v3 ? vs3 S3 Sh3];subst;inversion Sh3;subst.
destruct a as[[a]| |];try discriminate S1.
intros M H;refine(YlTd _ records acc a M H Acc Ra Ou Li _ M H);reflexivity.
Qed.
  Lemma drop_row:settled asb x 0 rate drop drop_fee.
Proof.
intros s t r k R M H E S W.
destruct(YdS drop s t r ltac:(vm_compute;reflexivity)M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
pose proof(Yao _ _(proj1 drop_keeps)(drop,s)(proj1 M)(proj2 drop_keeps)_ _ E)as Same;cbn[snd]in Same.
assert(Eqr:room t=room s)by(unfold room,YoG;rewrite Same;reflexivity).
enough(k<=drop_fee)by(rewrite Eqr;lia).
enough(Q:calm s drop drop_fee)by exact(Q M H t r k E S ltac:(lia)W).
clear t r k E S W Rt Ht Same Eqr M H.
destruct(YRv(strlit "bal_remove_change")drop _ x s drop_closed drop_scope(proj1 drop_own)(proj2 drop_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
destruct(Yliz c args(Qca.lreach_sub asb x c z L)Here)as(e1&e4&kd& ->).
cbn[extra.OPT_MMAP eval]in A;destruct(eval z e1)as[v1|];[|discriminate A];destruct(eval z e4)as[v4|];[|discriminate A];injection A as<-.
inversion Sh as[|? a ? vs1 S1 Sh1];subst;destruct v1 as[[a]| |];try discriminate S1.
refine(YlTi _ kd records acc a My Acc Ra Ou Li _ _ _);reflexivity.
Qed.
Lemma get_row:settled asb x 0 rate getc QdvV.code_fee.
Proof.
intros s t r k R M H E S W.
destruct(YRv(strlit "get_code")getc _ x s get_closed get_scope(proj1 get_own)(proj2 get_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
destruct(site_state c z ls L)as(Mz&My& (acc&records&Acc&Ra&Ou&Li) &Cr&Al).
destruct(YZ1 z _ args _ ls rt[(strlit "code_hash",One);(strlit "addr",One)](proj1 Mz)En ltac:(vm_compute;reflexivity))as(vs&A&Eq&Sh).
inversion Sh as[|? a ? vs1 S1 Sh1];subst;inversion Sh1 as[|? b ? vs2 S2 Sh2];subst;inversion Sh2;subst.
destruct a as[[a]| |];try discriminate S1;destruct b as[[b]| |];try discriminate S2.
refine(Ylje _ My H Cr(ex_intro _ a(ex_intro _ b eq_refl))r t k E _ W _);destruct r as[[]|];try discriminate S;try discriminate;reflexivity.
Qed.
Local Abbreviation startb:=(Yh guestFn_idx_start_account).
Lemma start_row:settled asb x 0 rate startb hit_fee.
Proof.
apply(YlVV asb x least_rate(N.le_refl _));intros s R.
destruct(YRv(strlit "idx_start_account")startb _ x s start_closed start_scope(proj1 start_own)(proj2 start_own)ltac:(vm_compute;reflexivity)(proj1 Mx)R)as(c&z&args&ls&rt&L&Here&En& ->).
exact(YljY z _(Sites c z L)eq_refl eq_refl eq_refl eq_refl).
Qed.
  Lemma row_site_ok f args n:row_site f args=Some n ->returned asb x 0 rate f args n.
Proof.
unfold row_site.
destruct(bool_decide(f=strlit "memeq"))eqn:Q0;[apply bool_decide_spec in Q0;subst f|clear Q0].
{ intro Q;cbv iota in Q;repeat(lazymatch type of Q with match ?e with _=>_ end=_=>destruct e eqn:? end;try discriminate Q).
injection Q as<-;lazymatch goal with Wd:(_=?32)=true|-_=>apply N.eqb_eq in Wd;exact(QdvV.memeq_three asb x _ _ _ Wd)end. }
repeat lazymatch goal with|-(if ?b then _ else _)=_ ->_=>let Q:=fresh in destruct b eqn:Q;[apply bool_decide_spec in Q;subst f;intros[= <-];apply Yl5q;intros ps body rt D|clear Q]end;[..|discriminate].
all:lazymatch type of D with FLOOKUP _ ?g=_=>first[assert(body=Yh guestFn_idx_start_account)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some(Yh guestFn_idx_start_account))by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact start_row|assert(body=balance)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some balance)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact balance_row|assert(body=nonce)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some nonce)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact nonce_row|assert(body=code_change)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some code_change)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact code_row_settled|assert(body=drop)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some drop)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact drop_row|assert(body=getc)as ->by(assert(D1:option_map(fun d=>fst(snd d))(FLOOKUP Yi g)=Some getc)by(vm_compute;reflexivity);rewrite D in D1;injection D1 as ->;reflexivity);exact get_row]end.
Qed.
End Row.
Local Opaque QdkB.site_quote QdjN.scan_quote least_rate row_fee YbX row_site.
End QdvY.
Module QdvZ.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QG Qaz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX QdgU.
Import QdjP Qht SiteTracker.
  Import QdjQ QdkE.
Theorem account_index_directory packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->indexed_rows lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(rows_clock _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(row_index input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly KB Hi Rx).
Qed.
End QdvZ.
Module Qdva.
Import Qaz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qb9 QT Qan Qd4 Qc1 QSq QJ QbR QN QG QaD QbO Qas Qb3 QzC Qau Qcv.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Import Qd2u QcP QKQ QBs QBj QCc QuN Qgo Q7I QH9 QU Qau.
Import HostMemory.
Import Qaj Qat QpH QcYv QqH Qab QyT QLj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QcD QeK Qzj Qb9 Qev Qas QeN QeX QT Qb3 Qan Qht QGf Qba QnJ QB0 Qc1 Qai Qaf QJ QbR QcF Qd3 QGa QmH Qcf5 QJK Qlq QY QN QG Qaz QvS Qyq QuJ Qcv QbU QcC.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
  Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:=forall p k,Y2N bs buf p k ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).
Import QdIp.
Definition Yljf(lo:N)(bs a:word 64):= (lo<=w2n a/\w2n a+8<=w2n bs) \/YD bs 72 a.
Theorem Yljg input ctxt s0 k out build ws bs pl rows n bo arr tx log buf fence first packet stop nib(floor:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ybb build ->FLOOKUP(globals build)YaF=Some(ValWord nib) ->Ya1 start ws ->w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->w2n bs+80<=w2n(YE bs) ->lo<=w2n bs -> (forall a,Yljf lo bs a ->104<=w2n a/\w2n a+8<=floor) /\ (forall a,Yljf lo bs a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\ (forall a,Yljf lo bs a ->Yew owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib(Sponge&_&_&w&K&Bound)Floor Buf Order Key Before.
rewrite(YiY input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaF=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
unfold lo in*;change(w2n YG)with 2701132496 in*.
unfold Yljf,YD.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold YbE;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yljh input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop) (Included:forall p k,original p k ->seed p k) (HighSubset:forall p k,YdL(Ydx arr)item p k ->reserve p k):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in forall a,lo<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory b a.
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands(ReadEntry&ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
assert(AtBuild:forall w q,Yay en w q ->Yay b w q).
{ intros w q Q;exact(Ypm en b w q Q(f_equal(@Yx HostMemory.HostMemory)Frame) (f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:Yj1 b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w&q&Gaps&Placed&Cache&Group).
exists w,q;exact(conj Gaps(conj(Ypg en b w bs Frame Placed)(conj(AtBuild w q Cache) (Ywg en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(YhbZ en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(YidM bs buf item arr ltac:(unfold lo in L;change(w2n YG)with 2701132496 in L;lia)Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(Yljg input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor D Root(reached_trans _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range&Selected&Words).
assert(C:code en=Yi)by exact(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop), (forall c l,pieces c l ->c=p/\l=k/\Y2N bs buf c l) ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces -> (account_snapshot b mid bs tx/\YjN b mid tx/\YbA mid msg/\YnD b mid tx/\ (YcB b bs ->YcB mid bs) /\YnK b bs bo arr tx buf lo mid/\ (forall a,YD tx 72 a ->memory mid a=memory b a) /\ Tables mid/\forall a,Yljf lo bs a ->memory mid a=memory b a) /\ Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(YkNa reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(Yljf lo bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor ltac:(intros c l J;destruct(Parts c l J)as(-> & -> &_);lia) (fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed AV AE AL)as(((AtMid&SepAt) &Desc&Keep) &Linked&_&Next&Snapshot&StableB&CarryAt&TxAt).
split;[do 8(split;[assumption|]);exact Keep|exact Next]. }
assert(One:forall p k(pieces:word 64->N->Prop),Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ ps rs zs=>YcP ps rs zs p k) -> (forall c l,pieces c l ->c=p/\l=k/\YdL(Ydx arr)item c l/\Y2N bs buf c l) -> (account_snapshot b mid bs tx/\YjN b mid tx/\YbA mid msg/\YnD b mid tx/\ (YcB b bs ->YcB mid bs) /\YnK b bs bo arr tx buf lo mid/\ (forall a,YD tx 72 a ->memory mid a=memory b a) /\ Tables mid/\forall a,Yljf lo bs a ->memory mid a=memory b a) /\ Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(YeA b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_&hp&ps&rs&zs&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_&Scratch&_).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Yba b top hp ix index(YaQ b top ix R) (YaQ b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(YimA b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)as(_&Rt&_&Apart).
assert(Seed:Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(YeA b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> &_&Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx/\YjN b mid tx/\YbA mid msg/\YnD b mid tx/\ (YcB b bs ->YcB mid bs) /\YnK b bs bo arr tx buf lo mid/\ (forall a,YD tx 72 a ->memory mid a=memory b a) /\ Tables mid/\forall a,Yljf lo bs a ->memory mid a=memory b a).
{ destruct Init as(X&_& (R&_) &_).
destruct R as(T&hp&ps&rs&zs&old&fresh&ix&Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&Heat) &_) &IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB&Snapshot&SepAt&Desc&Linked&CarryAt&TxAt& (Y&Ext&RegY&WorkY) &Keep).
intros a La Ua;exact(Keep a(or_introl(conj La Ua))).
Qed.
End Qdva.
Module Qdvb.
Import Qlp.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QQ QaH Qai QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX Qn4 QcJ QfI Qn8 Qah QgZ QeD Qbp Qac QT Qq6 Qcj QhO.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QjX QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qcj Qiq Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QgZ.
Import QT Qag Qil QiK QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab Qng Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qjo Qqg QeD.
Import panSem.
Import QtX Qah QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QuX QpQ QcvK Qd7J QcG Qau.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qag Qah QQ QJ QN QG.
Import QdcX Qat Qau.
Import Qddq Qag QaQ Q23 QaWd.
Import Qdds QJe QdbD IRTansyEdgeDecoderExtras.
Import QAr.
Open Scope N_scope.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Import QdfG QxQ Qde8.
  Definition registry(start s:S0):Prop:=exists ws lo hi,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ YlNH start s ws lo hi/\ (forall a,hi<=w2n a ->Yc1 start a/\88<=w2n a).
Lemma Ylji(start s t:S0):registry start s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,Yc1 start a ->88<=w2n a ->w2n a<=w2n ws ->memory t a=memory s a) ->registry start t.
Proof.
intros(ws&lo&hi&Ws& (Base&High&Layout) &Low)Dom Byte W Keep.
exists ws,lo,hi;split;[now rewrite W|split;[|exact Low]].
split;[exact Base|split;[exact High|]].
apply(YGK start s t _ _ _ Layout Dom Byte).
- exact(Keep ws Ws ws(proj1(Low ws High))(proj2(Low ws High))(N.le_refl _)).
- intros a A B;exact(Keep ws Ws a(proj1(Low a A))(proj2(Low a A))ltac:(lia)).
Qed.
Definition window(a b:word 64)(n:N):Prop:=b=a/\n=24.
Lemma Yljj(s:S0)ws a:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n a<=w2n ws ->Yga(window a)s.
Proof.
intros Ws Le v item Live p len(-> & ->)b n Seg.
destruct Live as(hp&_&_&_&_& (Name&_&_&Room&Ready)).
rewrite Ws in Name;injection Name as<-.
pose proof(QayT.ready_segments_above s hp item Ready b n Seg).
unfold YU;left;lia.
Qed.
Theorem Yljk input ctxt s0 k c(s:S0):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbI start c ->Ypb start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~Yl3 s ->Yrj s c ->YoD start s ->registry start s ->forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->c<clock x ->registry start x.
Proof.
intros D start U P Seeds Heads At Low Open Meter Db R x Pre On Late.
destruct(YlKS input ctxt s0 k c s D U P Seeds Heads At Low Open Meter)as(bs&Bs&Keep).
pose proof(Qcj.Yck s x Pre)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
destruct code_pins as(W1&W2&B1&B2).
refine(Ylji start s x R(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))(Qbk.reached_byte_order _ _ _ _ Rx) (proj2(Yaf(strlit "ws")past_start W2 _ _ _ _(proj1 Ms)W1 Rx))_).
intros ws Ws a Spot Floor Above.
destruct Db as(ws' &bs' &tab&child&kinds&live&Ws' &Bs' &Slot&Room&End&_).
rewrite Ws in Ws';injection Ws' as<-;rewrite Bs in Bs';injection Bs' as<-.
refine(Keep(window a)_(Yljj s ws a Ws Above)x Pre On Late a 24 a(conj eq_refl eq_refl)_).
- intros b len(-> & ->);split;[exact Spot|split;[exact Floor|split;lia]].
- unfold YD;lia.
Qed.
End Qdvb.
Module Qdvc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qat QJ QN QT QG Qaf QaX Qab Qbk Qa9 Qan QxQ.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QaoR Qai Qaf QJ QxQ QN Qat QG.
Import lemmas.
Import Qbo7 Qbo9 Qaf QbY Qbk Qb8 QT Qag QfS Qai QJ QxQ QN Qat QG QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB Qdds QdeT QdeW.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdeX QdeG Qdds Qddq Qag Quw Qbb Qddr QcJ Qdef Qdvb.
Theorem Yljl input ctxt s0 k b sys lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body sys ->lower<=clock sys ->memaddrs t=memaddrs b ->be t=be b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals b)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals b)(strlit "bs") ->QdeG.low_kept start cell b t ->registry start t.
Proof.
intros D start U P Rb First Time Dom Byte Cell W B Keep.
destruct(Yk4H input ctxt s0 k b sys lower D U P Rb First Time)as(ws&bs&lo&hi&Ws&Bs&Gap&Lo&Hi&High&Layout&Low&Origin).
rewrite Ws in Cell;injection Cell as<-.
destruct(YlMY input ctxt s0 k b sys lower D U P Rb First Time)as(w&bs0&tab&child&kinds&live&W0&Bs0&End&Fa&Slot&Spot).
rewrite Ws in W0;injection W0 as<-.
pose proof Fa as(_&_&Room&_).
destruct(YlLu b ws tab Slot Room)as(F1&F2).
assert(Small:Parameters.sourceBase<=lo)by(eapply N.le_trans;[|exact Lo];vm_compute;discriminate).
assert(Base:88<=w2n YG)by(vm_compute;discriminate).
exists ws,lo,hi;split;[now rewrite W|split;[|intros a A;split;[exact(proj1(Low a A))|lia]]].
split;[exact Small|split;[exact High|]].
apply(YGK start b t _ _ _ Layout Dom Byte).
- exact(Keep b Rb ws(Low ws High)ltac:(lia)).
- intros a A Bound;exact(Keep b Rb a(Low a A)ltac:(lia)).
Qed.
Theorem Yljm input ctxt s0 k b lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->beacon_entered b lower ->low_kept start cell b t ->registry start t.
Proof.
intros D start U P Rb Rt W(sys&First&Time)Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Rb)as C.
destruct code_pins as(_&Ws&_&Bs).
exact(Yljl input ctxt s0 k b sys lower t cell D U P Rb First Time(YbH _ _ _ _ Rt)(reached_byte_order _ _ _ _ Rt)W(proj2(Yaf _ _ Ws _ _ _ _ C(proj1 system_pins)Rt)) (proj2(Yaf _ _ Bs _ _ _ _ C(proj2 system_pins)Rt))Keep).
Qed.
End Qdvc.
Module Qdvd.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM QY.
Import QsE QpK QJ QY.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 Qnv Qcl Qcn Qxq Qdhs QpU Qdhy.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qg2 QaP Qm0 Qav.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY Qav.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qgs Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qcl Qcn Qa2 QFR QGU QHQ Qdx Qcg QHI QIO QrP QsJ.
Import QrP QsJ Qnv QGP QKa QeW QKA Qdhs.
Import Qdhy QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdi7.
Import QT3 QUT QWv QWP.
Import QiA.
Import Qdhs QdiH QdiI QlM QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QsE Qcl Qcn Qfl QpK Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qnv Qdim.
Import QdhH QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QwW QJ QeC Qfo.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM QY.
Import QsE QpK QJ QY.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 Qnv Qcl Qcn Qxq Qdhs QpU Qdhy.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qg2 QaP Qm0 Qav.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY Qav.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW Qgs Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qcl Qcn Qa2 QFR QGU QHQ Qdx Qcg QHI QIO QrP QsJ.
Import QrP QsJ Qnv QGP QKa QeW QKA Qdhs.
Import Qdhy QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdi7.
Import QT3 QUT QWv QWP.
Import QiA.
Import Qdhs QdiH QdiI QlM QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QsE Qcl Qcn Qfl QpK Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qnv Qdim.
Import QdhH QWE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdhJ Qdiz Qdiy Qdj2 QWE QdhS Qdj5 QdiC Qdj6.
Import Qdj8 QdjA.
Import panSem.
Import QdjD.
  Import QdjE QdjG.
Import Qav Qcl Qfl.
  Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Definition Yljn:=List.map strlit["destroy_storage";"htab_union_into";"htab_truncate";"state_restore";"calculate_blob_gas_price"].
Definition body_named f:prog 64:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Definition Yljo:list(prog 64):=Eval vm_compute in List.map body_named Yljn.
Definition far_mark(q:prog 64):bool:=List.existsb(fun b=>QSs.Yj2 b q)Yljo.
Fixpoint named_in(p:prog 64):list mlstring:=match p with|Seq a b|If _ a b=>List.app(named_in a)(named_in b) |While _ a|Dec _ _ _ a=>named_in a|DecCall _ _ f _ a=>f::named_in a|panLang.Call(Some(_,Some(_,(_,h))))f _=>f::named_in h|panLang.Call _ f _=>[f] |_=>[]end.
Fixpoint gather n(seen todo:list mlstring):list mlstring:=match n with O=>seen|Datatypes.S m=>match todo with[]=>seen|f::r=>if Qoj.in_list seen f then gather m seen r else gather m(f::seen)(List.app(named_in(body_named f))r)end end.
Definition Yljp:list mlstring:=Eval vm_compute in gather 3000[] (named_in indexb).
Definition below f:bool:=Qoj.in_list Yljp f.
Lemma below_closed:List.forallb(YaD far_mark below)(functions guestAst)=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yljq:excludes_site far_mark below indexb=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma far_marked:List.forallb(fun f=>far_mark(body_named f))Yljn=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Definition extra_ok(a:mlstring*N):bool:=Qoj.in_list Yljn(fst a) || (Ydc(fst a)(strlit "decode_witness_to_mpt")&&(QsE.capped_decoder_price<=?snd a)) || (Ydc(fst a)(strlit "ws_account_leaf")&&(leaf_new<=?snd a)).
Lemma extras_checked:List.forallb extra_ok extras=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work Yljo Yljp extras leaf_new QsE.capped_decoder_price.
Lemma far_away {F}(y:state 64 F)f u:code y=Yi ->Qoj.in_list Yljn f=true ->reached indexb y(body_named f)u ->False.
Proof.
intros Cy N R;pose proof(YaR far_mark below below_closed indexb y _ u Cy Yljq R)as Q.
apply List.existsb_exists in N as(g&In&E);apply bool_decide_spec in E;subst g.
pose proof(proj1(List.forallb_forall _ _)far_marked f In)as X;cbv beta in X;congruence.
Qed.
Theorem Yljr {F}(root:prog 64)(start y:state 64 F):code y=Yi ->reached root start indexb y ->YbZ root start(Yh guestFn_decode_witness_to_mpt)QsE.capped_decoder_price ->Y7z indexb y.
Proof.
intros Cy Ry Dec;unfold Y7z,more_extras;apply List.Forall_app;split;[|exact(decoder_given indexb y)].
apply List.Forall_forall;intros a In ps body sh D.
pose proof(proj1(List.forallb_forall _ _)extras_checked a In)as Ok;unfold extra_ok in Ok.
assert(Eb:body=body_named(fst a))by(unfold body_named;rewrite D;reflexivity).
apply orb_true_iff in Ok as[Ok|Ok];[apply orb_true_iff in Ok as[Ok|Ok]|].
- intros s r t k Rs;exfalso;subst body;exact(far_away y(fst a)s Cy Ok Rs).
- apply andb_true_iff in Ok as(N&Le);apply N.leb_le in Le;destruct(Yc8(fst a)(strlit "decode_witness_to_mpt"))as[Ea|];[|discriminate N].
assert(E2:body=Yh guestFn_decode_witness_to_mpt)by(rewrite Eb,Ea;vm_compute;reflexivity);rewrite E2 in*.
intros s r t k Rs M E Nt W;exact(N.le_trans _ _ _(Dec s r t k(reached_trans _ _ _ _ _ _ Ry Rs)M E Nt W)Le).
- apply andb_true_iff in Ok as(N&Le);apply N.leb_le in Le;destruct(Yc8(fst a)(strlit "ws_account_leaf"))as[Ea|];[|discriminate N].
assert(E2:body=Yh guestFn_ws_account_leaf)by(rewrite Eb,Ea;vm_compute;reflexivity);rewrite E2 in*.
intros s r t k Rs M E Nt W;exact(N.le_trans _ _ _(leaf_new_price F s r t k M E Nt W)Le).
Qed.
  Theorem Yljs:covered_starts(fun _ _ s0 k=>forall y,reached QG.entry_call(set_clock k s0)indexb y ->code y=Yi ->Y7z indexb y).
Proof.
refine(Ya8 _ _ _ QpK.YkOD).
intros input ctxt s0 k Dec y Ry Cy;exact(Yljr _ _ y Cy Ry Dec).
Qed.
End Qdvd.
Module Qdve.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QaP Qot QbM QY.
Import Qcz QJ QY QcR.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay QaL QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 Qcl Qcn Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QaS QJ QY QeQ Qg2 QaP Qad Qm0 Qcz Qme Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY Qav QaS.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW.
Import Qjc SiteTracker Qae Qad.
Import Basic.
Import Qaw Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QU QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QfW Qac QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qai QeW QcJ QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn QcR Qb6 Qcy Qa2 Qaq Qdx Qcz Qcg.
Import Qsp QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdi7.
Import QT3 QUT QWv QWP.
Import QiA.
Import Qdhs QlM Qca QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qcl Qcn Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qdim QdiM.
Import Qdfi QdiL QdiM QdhH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QiA QwW QJ QTD QeC Qfo.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QcR QaP Qot QbM QY.
Import Qcz QJ QY QcR.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay QaL QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qcz Qds Qfo Qcg QF2 Qcl Qcn Qdhs QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QaS QJ QY QeQ Qg2 QaP Qad Qm0 Qcz Qme Qav.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ QY Qav QaS.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW.
Import Qjc SiteTracker Qae Qad.
Import Basic.
Import Qaw Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QU QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QfW Qac QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qai QeW QcJ QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn QcR Qb6 Qcy Qa2 Qaq Qdx Qcz Qcg.
Import Qsp QGP QeW QKA Qdhs.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA.
Import Qdi7.
Import QT3 QUT QWv QWP.
Import QiA.
Import Qdhs QlM Qca QnC QM3.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qcl Qcn Qfl QQ Qcz Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QdiK.
Import Qdim QdiM.
Import Qdfi QdiL QdiM QdhH.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdhJ Qdiz Qdiy Qdj2 QTD QdhS Qdj5 QdbF QdiC Qdj6.
Import Qdj8 QdbF QdjA.
Import panSem.
Import QdjD.
  Import QdjE QdjG QdmT.
Import Qb6 Qem Qcl Qcn Qfl Qay Qdc QPM QaP QaX QWA Qaq QbY Qav QlY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qai Qae QaL Qa9 Qau QaQ Qab Qad QvP Qh5 QZ QaM QQ QbF Qac QJ QN QG QUY Qsj QlT Qyj Qev Qaw QY QFF QSQ QeN QaT Qat QaJ Q3l QdIm QBf QdIw Q7s QdPU QRV QdPu QdPw QXS QdgU QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QZ QaS QJ QY QeQ Qg2 QaP Qad Qm0 Qcz Qme Qav.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg Qac QXS Qcz.
Import IRPreSettled.
Import words alignment.
Import QU QQ.
Import QNJ Qay QT.
Import option.
Import QN QT.
Import QQ Qay FrameIterationWork QY QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcz Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg Qad QAf.
Import List.
Import QdgU QdVb Qdgb Qdgd Qdge Q83 IRPreSettled.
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
Import QT QN QJ QbY Qay Qav Qac QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaX QlY QWA QaM Qaq.
Import words alignment.
Import SourceSemantics.
Import Qac QbY Qav QlY Qh5 Qas QET QaM QG QT QN QJ QQ QU Qai Qow QOD QZ QaQ Qcy Qha Qef QhA Qkb Qad Qae QY QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QZ QT QU Qqh QQ Qai QJ QN Qat QG Qae.
Import HostMemory.
Import QaL Qa9 Qau QaQ Qab Qad QvP Qh5 QZ QaM QQ QbF Qac QJ QN QG QUY Qsj QlT Qyj Qev Qaw QY QFF QSQ QeN QaT Qat QaJ Q3l QdIm QBf QdIw Q7s QcJ Qai QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qaw Qcy Qb6 Qai Qem QeN Qcl Qcn Qfl.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import list.
Import Qsx QoT Qhj Qem QZ QaS QJ QY QeQ Qg2 QaP Qad Qm0 Qcz Qme Qav.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg Qac QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR.
Import Qab QdQ9 QdJC QdJB QdJ8 QdJD Qcn Qcl QcR QdQA QdTl QXS.
Import IRPreSettled.
Import QdTm Q83 Qdgn.
Open Scope N_scope.
Import Qb6 Qdc QPM QaX QWA Qaq QbY QlY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF Qqh Qai Qae Qa9 Qau QaQ Qab.
Import QvP Qh5 QbF QG QUY Qsj QlT Qyj Qev Qaw QFF QSQ QaT Qat QaJ Q3l QdIm QBf QdIw Q7s QdPU QRV QdPu QdPw QdgU QdgY.
Import Qsx QoT Qhj Qem QZ QaS QeQ Qg2 QaP Qad Qm0 Qme Qav Qsy Qaso QaL QeN Qac QXS.
Import IRPreSettled.
Import QNJ QN QT.
Import QQ Qay FrameIterationWork QY QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcz Qcg Qvu QbM QAf.
Import QdKr QeC Qfo Q7h.
Import QAf.
Import QdgU QdVb Qdgb Qdgd Qdge Qdc QPM QaX QWA Qaq QbY QlY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF Qqh Qae Qa9 Qau QaQ.
Import QvP Qh5.
Import QbF QUY Qsj QlT Qyj Qev QFF QSQ QaT Qat QaJ Q3l QdIm QBf QdIw Q7s QcJ.
Import QG Qaw Qcy Qb6 Qai.
Import QU QT QQ QN QbM Qay.
Import Qsx QoT Qhj Qem QZ QaS QJ QY QeQ Qg2 QaP Qad Qm0 Qcz Qme Qav Qsy Qaso QaM QaL QeN Qcg Qac QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdQ9 QdJC QdJB QdJ8 QdJD Qcn Qcl QcR QdQA QdTl QXS.
Import IRPreSettled.
Import QdTm Q83 Qdgn Qdgo QiA.
Import QdVc QdhZ Q83.
Import ProtectedGlobal.
Import QdVc Qcz QAf.
Import IRPreSettled.
Import QJ QaJ QnC Qdhc.
Import Qdhd QdVb QRV Qc2 QbO Q3o QHT Qpl.
Local Opaque evaluate Yi guestAst source_work.
Import QJe Qdfp QTD Qdfi QdjA QVI QdVU Qdhe Qdho QbTr QaXB QbTt Qs2 QbO Qc2 Q3o QuF Qav Qcl Qfl.
Import QCJ.
Import Parameters SourceSemantics.
Import Qai Qcy Qb6 Qaw Qcn QcR.
Import QdbE.
  Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation preb:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Local Abbreviation rootb:=(Yh guestFn_ws_storage_root_of).
Local Abbreviation optionalb:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation leafb:=(Yh guestFn_decode_account_from_leaf).
Local Abbreviation code:=panSem.code.
Section State.
Context {F:Type}.
Implicit Types s t u y w x:state 64 F.
  Definition Yljt(bs:word 64)s:Prop:=exists ws child nib kinds live lo hi,slab_forest s ws bs child nib kinds live/\YHj s ws bs lo hi/\hi<=w2n ws.
Definition Y97 y:Prop:=exists bs,FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs) /\Yljt bs y.
Definition low_kept(bs:word 64)s t:Prop:=(forall g,List.In g YiO ->FLOOKUP(globals t)g=FLOOKUP(globals s)g) /\ forall a:word 64,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Lemma Ylju bs s t:Yljt bs s ->low_kept bs s t ->Yljt bs t.
Proof.
intros(ws&c&nib&ki&li&lo&hi&Fo&Pr&Hi)(G&K).
pose proof Fo as(_&_&_&_&_&_&_&_&_&_&Fr&_).
assert(B:88<=w2n ws)by(refine(N.le_trans _ _ _ _ Fr);vm_compute;discriminate).
exists ws,c,nib,ki,li,lo,hi;split;[|split;[|exact Hi]].
- refine(slab_move s t ws bs c nib ki li Fo G _);intros a La Ua;apply K;lia.
- intros u Al Gu Ku;refine(Pr u Al _ _);[rewrite Gu;apply G;left;reflexivity|].
intros a La Ua;rewrite(Ku a La Ua);apply K;lia.
Qed.
Lemma Yljv bs s t:Yj t=Yj s ->low_kept bs s t.
Proof.
intro E;split;[intros g _;exact(f_equal(fun x:state 64 F=>FLOOKUP(globals x)g)E)|intros a _ _;exact(f_equal(fun x:state 64 F=>memory x a)E)].
Qed.
  Definition Yljw(bs buf:word 64)s:Prop:=exists hp r,Yn s hp/\w2n hp<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yan s bs 72(Yo r) /\Ybl s hp r/\w2n bs+80<=w2n hp/\ (forall b n,YV r b n ->YU(n2w 88)(w2n bs+80-88)b n) /\(forall b n,YV r b n ->YU b n buf 64).
Definition Y36 bs buf s:Prop:=Yljw bs buf s/\Yljt bs s.
Lemma ready_frame bs buf s t:Y36 bs buf s ->Yj t=Yj s ->Y36 bs buf t.
Proof.
intros((hp&r&H&Hi&Bs&Slot&Ready&Rest) &Sl)E.
assert(G:globals t=globals s)by(change(globals(Yj t)=globals(Yj s));now rewrite E).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(Yj t)=memory(Yj s));now rewrite E).
split;[|exact(Ylju bs s t Sl(Yljv bs s t E))].
exists hp,r;split;[unfold Yn;rewrite G;exact H|split;[exact Hi|split;[rewrite G;exact Bs|split;[|exact(conj(Yv5 s t hp r E Ready)Rest)]]]].
unfold Yan,Yl in*;rewrite Dom,Mem;exact Slot.
Qed.
Lemma entry_ready y:YSf y ->YlRp y ->Y97 y ->exists bs buf,FLOOKUP(globals y)Ybm=Some(ValWord buf) /\w2n bs+80<=w2n buf/\w2n buf+64<dimword 64/\Y36 bs buf y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&_&K&_)Ord(b0&B0&Sl).
destruct Ts as((Own&Cat) &_).
destruct Own as(hp&o1&f1&w1&H&_&Hi&O1' &O2' &O3' &O4' &O5' &Bs&_).
assert(b0=bs)as ->by(rewrite Bs in B0;injection B0 as ->;reflexivity).
destruct Cat as(h2&segs&recs&zones&old&fresh&ix&H2&_&Old&_& (Rdy&_) &_).
assert(h2=hp)as ->by(unfold Yn in H,H2;rewrite H in H2;injection H2 as ->;reflexivity).
destruct(Ord bs buf Bs K)as(O1&O2).
apply List.Forall2_app_inv_l in Old as(blocks&last&_&Last& ->).
inversion Last as[|row r rs none Row Rest];subst;inversion Rest;subst.
destruct Row as(Slot&Size&_).
destruct(Rdy r ltac:(apply List.in_or_app;left;apply List.in_or_app;right;left;reflexivity))as(Ready&Ap).
exists bs,buf;split;[exact K|split;[exact O1|split;[exact O2|split;[|exact Sl]]]].
exists hp,r;split;[exact H|split;[exact Hi|split;[exact Bs|split;[exact Slot|split;[exact Ready|split;[lia|split]]]]]].
- intros b m Seg;refine(Ap _ _ b m _ Seg);left;unfold YbE;do 5 right;split;reflexivity.
- intros b m Seg.
assert(Reg:YdP(YbE bs pl rows n log bo arr(Qas.BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;do 4 right;left;cbn[Qas.builder_base Qas.YqB];split;[reflexivity|].
rewrite Qb15.w2n_add_small by(change(w2n(n2w 64:word 64))with 64;exact O2);change(w2n(n2w 64:word 64))with 64;lia. }
pose proof(Ap buf 64 b m Reg Seg)as Q;unfold YU in*;tauto.
Qed.
  Lemma Yljx bs buf p s t:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<dimword 64 ->evaluate(p,s)=(None,t) ->low_kept bs s t.
Proof.
intros Piece M K O1 O2 Run.
destruct(YKo s t buf p Piece(proj1 M)K ltac:(lia)Run)as(_&Around).
split;[|intros a La Ua;apply Around;left;lia].
intros gk _;refine(ProtectedGlobal.globals_check_sound gk _(Yuj gk 5)p _ s t _(proj1 M)Run);destruct Piece as[->|[->| ->]];reflexivity.
Qed.
Lemma Yljy bs buf p s t:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<dimword 64 ->Y36 bs buf s ->evaluate(p,s)=(None,t) ->Y36 bs buf t/\mapped t/\Ya t(strlit "kb")buf.
Proof.
intros Piece M K O1 O2((hp&r&H&Hi&Bs&Slot&Ready&Top&Low&Ap) &Sl)Run.
destruct(YKo s t buf p Piece(proj1 M)K ltac:(lia)Run)as(Lc&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:forall g,FLOOKUP(globals t)g=FLOOKUP(globals s)g).
{ intro gk;refine(ProtectedGlobal.globals_check_sound gk _(Yuj gk 5)p _ s t _(proj1 M)Run);destruct Piece as[->|[->| ->]];reflexivity. }
split;[split|split;[exact(YI _ _ _ _ Run M)|unfold Ya in*;rewrite Lc;exact K]].
- exists hp,r;unfold Yn in*;rewrite !Gl.
split;[exact H|split;[exact Hi|split;[exact Bs|split;[|split;[|split;[exact Top|split;[exact Low|exact Ap]]]]]]].
+destruct Slot as(D&V);split;[rewrite Dom;exact D|].
unfold Yl in*;rewrite Around;[exact V|left;rewrite Qb15.w2n_add_small;change(w2n(n2w 72:word 64))with 72;lia].
+pose proof Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte _).
intros b n a Seg(Lo&Up);specialize(Ap b n Seg);unfold YU in Ap;apply Around;lia.
- refine(Ylju bs s t Sl _);split;[intros g _;apply Gl|intros a La Ua;apply Around;left;lia].
Qed.
  Lemma record_low bs buf s t rv:mapped s ->Y36 bs buf s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->low_kept bs s t.
Proof.
intros M((hp&r&H&Hi&Bs&Slot&Ready&Top&Low&_) &Sl)Run.
destruct(Qrz.Yp7 s t bs(Yo r)rv(proj1 M)Bs Slot Run)as(en&fin&v&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
split.
{ exact(QdcR.keys_run _ s t _(proj1 M)(proj2 QdcR.marks_keep)Run). }
intros a La Ua;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
change(memory fin a=memory en a).
assert(Bn:w2n(n2w 88:word 64)=88)by reflexivity.
refine(Ylk en fin hp r key(n2w 1)v(Yv5 s en hp r Entry Ready)Ptr Hi Me T K V Body(n2w 88)(w2n bs+80-88)a _ _ _ _ _);rewrite ?Bn;try lia.
- refine(proj1(Qat.YfV(fun b n=>b=n2w 88/\n=w2n bs+80-88)r)_ _ _(conj eq_refl eq_refl)).
intros b n c k(-> & ->)Seg;exact(Low c k Seg).
- unfold YD;rewrite Bn;lia.
Qed.
  Definition Yljz(w:state 64 F):Prop:=leaf_here w/\exists top lo hi,YgGl w lo hi/\YaJ top(globals w) /\hi<=top.
Lemma Ylk0 w x:Yljz w ->Yj x=Yj w ->Yljz x.
Proof.
intros(Lf&top&lo&hi&I&Al&Hi)E;split;[exact(leaf_here_frame w x Lf E)|exists top,lo,hi;split;[|split;[|exact Hi]]].
- intros en out present ptr len Fr;exact(I en out present ptr len(eq_trans Fr E)).
- rewrite(f_equal(fun q:state 64 F=>globals q)E:globals x=globals w);exact Al.
Qed.
Lemma Ylk1 bs w:mapped w ->Yljt bs w ->YaJ(w2n bs)(globals w) ->Yljz w.
Proof.
intros M(ws&c&nib&ki&li&lo&hi&Fo&Pr&Hi)Al.
pose proof Al as(hp&Hp&Up&Lim).
pose proof Fo as(Ws&Nib&Sc&_&_&_&_&_&Room&_&Fr&Nl).
split;[exists bs,ws,c,nib,ki,li,hp;split;[exact Fo|split;[exact Hp|split;[exact Up|exact Lim]]]|].
exists(w2n bs),lo,hi;split;[|split;[exact Al|lia]].
exact(YgGt w hp ws nib lo hi M Hp Lim Sc(Pr w Al eq_refl(fun _ _ _=>eq_refl))Fr Nib Nl).
Qed.
End State.
  Definition get_mark f:=Qoj.in_list[strlit "get_pre_tx_storage"]f.
Lemma Ylk2:excludes_site world_mark(fun f=>get_mark f||YlPH f)indexb=true/\excludes_site world_mark(fun f=>world_only f||YlPH f)preb=true/\ excludes_site QdcW.decode_mark(fun f=>get_mark f||QdcW.Y7p f)indexb=true/\ excludes_site QdcW.decode_mark(fun f=>world_only f||QdcW.Y7p f)preb=true/\ excludes_site QdcW.decode_mark(fun f=>Qoj.in_list[strlit "ws_storage_root_of"]f||QdcW.Y7p f)worldb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylk3:forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs Ye0O)=true/\ forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs(Ye0P(strlit "addr")8 20))=true/\ forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs(Ye0P(strlit "key")28 32))=true/\ forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs index_hit)=true/\ forallb(fun q=>negb(YNX(strlit "ws_get_storage")q))(subs pre_hit)=true/\ forallb(fun q=>negb(YNX(strlit "ws_get_storage")q))(subs QlM.record_call)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylk4:exists k1 s1 a1 q1 k2 s2 a2 q2,Yq7 true=DecCall k1 s1(strlit "get_pre_tx_storage")a1 q1/\pre_tail=DecCall k2 s2(strlit "ws_get_storage")a2 q2/\ forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs q1)=true/\forallb(fun q=>negb(YNX(strlit "ws_get_storage")q))(subs q2)=true.
Proof. do 8 eexists;split;[reflexivity|split;[reflexivity|vm_compute;split;reflexivity]]. Qed.
Lemma Ylk5:(exists ps r0,FLOOKUP Yi(strlit "get_pre_tx_storage")=Some(ps,(preb,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "ws_get_storage")=Some(ps,(worldb,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "ws_storage_root_of")=Some(ps,(rootb,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "ws_get_account_optional")=Some(ps,(optionalb,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "record_pre_state_read")=Some(ps,(Yh guestFn_record_pre_state_read,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "stor_lookup")=Some(ps,(Yh guestFn_stor_lookup,r0))) /\ (exists ps r0,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,r0))).
Proof. vm_compute;repeat split;do 2 eexists;reflexivity. Qed.
Section Way.
Context {F:Type}.
Implicit Types s t u y w x:state 64 F.
  Definition way(bs:word 64)s t:Prop:=low_kept bs s t/\memaddrs t=memaddrs s/\be t=be s.
Lemma Ylk6 bs s t u:way bs s t ->way bs t u ->way bs s u.
Proof.
intros((G1&K1) &D1&B1)((G2&K2) &D2&B2);split;[split|split;congruence].
- intros g I;rewrite(G2 g I);exact(G1 g I).
- intros a La Ua;rewrite(K2 a La Ua);exact(K1 a La Ua).
Qed.
Lemma Ylk7 bs s t:Yj t=Yj s ->way bs s t.
Proof. intro E;split;[exact(Yljv bs s t E)|split;[exact(f_equal(fun x:state 64 F=>memaddrs x)E)|exact(f_equal(fun x:state 64 F=>be x)E)]]. Qed.
Lemma body_is x f args b ls rt p:code x=Yi ->(exists ps r0,FLOOKUP Yi f=Some(ps,(p,r0))) ->QJ.entry_call x f args b ls rt ->b=p.
Proof. intros C(ps&r0&D)En;exact(QgJ.lookup_body x _ _ _ _ _ _ _ _ C En D). Qed.
Lemma Ylk8 bs p s t r:evaluate(p,s)=(r,t) ->low_kept bs s t ->way bs s t.
Proof. intros E K;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_);split;[exact K|split;[exact Dom|exact Byte]]. Qed.
Ltac no_call Here:=exfalso;cbn[YJ]in Here;first[contradiction Here|destruct Here as[Bad _];vm_compute in Bad;discriminate Bad].
Theorem Ylk9 bs buf y c x args:mapped y ->FLOOKUP(globals y)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<dimword 64 ->Y36 bs buf y ->lreach indexb y c x ->YJ c(strlit "get_pre_tx_storage")args ->mapped x/\Y36 bs buf x/\way bs y x.
Proof.
intros M KB O1 O2 R L Here;destruct Ylk3 as(N1&N2&N3&N4&_).
rewrite YlS4 in L.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ L)as[(-> &_)|(v&V&L1)];[no_call Here|].
cbn[eval]in V;rewrite KB in V;injection V as<-.
set(s1:=set_var(strlit "kb")(ValWord buf)y)in*.
assert(P:mapped s1/\Ya s1(strlit "kb")buf/\Y36 bs buf s1/\way bs y s1).
{ split;[exact M|split;[unfold Ya,s1;apply YnZ|split;[exact(ready_frame bs buf y s1 R eq_refl)|exact(Ylk7 bs y s1 eq_refl)]]]. }
clearbody s1.
assert(Step:forall p q s,YvZ p ->forallb(fun q=>negb(YNX(strlit "get_pre_tx_storage")q))(subs p)=true ->lreach(Seq p q)s c x ->mapped s/\Ya s(strlit "kb")buf/\Y36 bs buf s/\way bs y s ->exists u,lreach q u c x/\mapped u/\Ya u(strlit "kb")buf/\Y36 bs buf u/\way bs y u).
{ intros p q s Kp Np Ls(Ms&Ks&Rs&Ws).
destruct(QjJ.YdW _ _ _ _ _ Ls)as[(-> &_)|[In|(u&E&Lu)]];[no_call Here|exfalso;exact(Yjh _ _ _ _ _ _ Np In Here)|].
destruct(Yljy bs buf p s u Kp Ms Ks O1 O2 Rs E)as(Ru&Mu&Ku).
exists u;split;[exact Lu|split;[exact Mu|split;[exact Ku|split;[exact Ru|]]]].
exact(Ylk6 bs y s u Ws(Ylk8 bs p s u _ E(Yljx bs buf p s u Kp Ms Ks O1 O2 E))). }
destruct(Step Ye0O _ s1(or_introl eq_refl)N1 L1 P)as(s2&L2&P2).
destruct(Step(Ye0P(strlit "addr")8 20)_ s2(or_intror(or_introl eq_refl))N2 L2 P2)as(s3&L3&P3).
destruct(Step(Ye0P(strlit "key")28 32)_ s3(or_intror(or_intror eq_refl))N3 L3 P3)as(s4&L4&M4&_&R4&W4).
unfold YlS3 in L4.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ L4)as[(-> &_)|(b&ls&rt&v&z&En&Run&_&_&L5)];[no_call Here|].
destruct Ylk5 as(_&_&_&_&_&_&Tg).
pose proof(body_is _ _ _ _ _ _ _(proj1 M4)Tg En)as ->.
pose proof(Qvg.Ysl(set_locals ls(dec_clock s4))z v(proj1 M4)Run)as Fz.
set(s5:=set_var(strlit "m")v(set_locals(locals s4)z))in*.
assert(F5:Yj s5=Yj s4)by exact Fz.
assert(M5:mapped s5)by exact(YI _ _ _ _ Run M4).
destruct(QjJ.YdW _ _ _ _ _ L5)as[(-> &_)|[In|(u&E&Lu)]];[no_call Here|exfalso;exact(Yjh _ _ _ _ _ _ N4 In Here)|].
destruct YlS8 as(g&rr&Hs);rewrite Hs in E;pose proof(YWh _ _ _ _ E)as ->.
destruct Ylk4 as(k1&sh1&a1&q1&k2&sh2&a2&q2&B1&_&Q1&_);rewrite B1 in Lu.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ Lu)as[(_& ->)|(b&l1&r1&v1&z1&_&_&_&_&Rest)];[|exfalso;exact(Yjh _ _ _ _ _ _ Q1 Rest Here)].
split;[exact M5|split;[exact(ready_frame bs buf s4 s5 R4 F5)|exact(Ylk6 bs y s4 s5 W4(Ylk7 bs s4 s5 F5))]].
Qed.
Theorem YlkA bs buf e c x args:mapped e ->Y36 bs buf e ->lreach preb e c x ->YJ c(strlit "ws_get_storage")args ->mapped x/\Yljt bs x/\YaJ(w2n bs)(globals x) /\way bs e x.
Proof.
intros M R L Here;destruct Ylk3 as(_&_&_&_&N5&N6);destruct Ylk5 as(_&_&_&_&Tr&Tl&_).
destruct pre_shape as(Ps&g&rr&Hs);rewrite Ps in L.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&v&z&En&Run&_&_&L1)];[no_call Here|].
pose proof(body_is _ _ _ _ _ _ _(proj1 M)Tl En)as ->.
pose proof(Q6S.Ydzr(set_locals ls(dec_clock e))z v(proj1 M)Run)as Fz.
set(s1:=set_var(strlit "v")v(set_locals(locals e)z))in*.
assert(F1:Yj s1=Yj e)by exact Fz.
assert(M1:mapped s1)by exact(YI _ _ _ _ Run M).
pose proof(ready_frame bs buf e s1 R F1)as R1.
destruct(QjJ.YdW _ _ _ _ _ L1)as[(-> &_)|[In|(u&E&Lu)]];[no_call Here|exfalso;exact(Yjh _ _ _ _ _ _ N5 In Here)|].
rewrite Hs in E;pose proof(YWh _ _ _ _ E)as ->.
destruct(QjJ.YdW _ _ _ _ _ Lu)as[(-> &_)|[In|(t&Er&Lt)]];[no_call Here|exfalso;exact(Yjh _ _ _ _ _ _ N6 In Here)|].
destruct Ylk4 as(k1&sh1&a1&q1&k2&sh2&a2&q2&_&B2&_&Q2);rewrite B2 in Lt.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ Lt)as[(_& ->)|(b&l1&r1&v1&z1&_&_&_&_&Rest)];[|exfalso;exact(Yjh _ _ _ _ _ _ Q2 Rest Here)].
assert(Hh:has_heap s1/\YaJ(w2n bs)(globals s1)).
{ destruct R1 as((hp&r&H&Hi&_&_&_&Top&_) &_);split;[exists 0|];exists hp;(split;[exact H|split;[lia|exact Hi]]). }
assert(Al:YaJ(w2n bs)(globals t)).
{ refine(YGM QlM.record_call s1 t(w2n bs)None(proj1 M1)_ _ _(proj2 Hh)Er I);vm_compute;reflexivity. }
destruct(Qjy.call_none _ _ _ _ Er)as(b&l2&r2&v2&z2&En2&Run2& ->).
pose proof(body_is _ _ _ _ _ _ _(proj1 M1)Tr En2)as ->.
pose proof(record_low bs buf(set_locals l2(dec_clock s1))z2 v2 M1(ready_frame bs buf s1(set_locals l2(dec_clock s1))R1 eq_refl)Run2)as Lk.
assert(W:way bs s1(set_locals(locals s1)z2))by exact(Ylk8 bs _(set_locals l2(dec_clock s1))z2 _ Run2 Lk).
split;[exact(YI _ _ _ _ Er M1)|split;[|split;[exact Al|exact(Ylk6 bs e s1 _(Ylk7 bs e s1 F1)W)]]].
exact(Ylju bs s1 _(proj2 R1)(proj1 W)).
Qed.
  Theorem YlkB y:mapped y ->YSf y ->YlRp y ->Y97 y ->exists bs,FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs) /\Yljt bs y/\ (forall w,reached indexb y worldb w ->Yljz w/\way bs y w) /\ forall u,reached indexb y leafb u ->exists w,reached indexb y worldb w/\Yljz w/\reached worldb w leafb u.
Proof.
intros M Facts Ord Sl;destruct(entry_ready y Facts Ord Sl)as(bs&buf&KB&O1&O2&R).
destruct Ylk2 as(S1&S2&S3&S4&_);destruct Ylk5 as(Tp&Tw&_).
assert(Pre:forall c x args b ls rt,lreach indexb y c x ->YJ c(strlit "get_pre_tx_storage")args ->QJ.entry_call x(strlit "get_pre_tx_storage")args b ls rt ->b=preb/\reached indexb y preb(set_locals ls(dec_clock x)) /\mapped x/\Y36 bs buf(set_locals ls(dec_clock x)) /\way bs y(set_locals ls(dec_clock x))).
{ intros c x args b ls rt L Here En;destruct(Ylk9 bs buf y c x args M KB O1 O2 R L Here)as(Mx&Rx&Wx).
pose proof(body_is _ _ _ _ _ _ _(proj1 Mx)Tp En)as ->;split;[reflexivity|].
split;[exact(QcK.Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En)|split;[exact Mx|split;[exact(ready_frame bs buf x(set_locals ls(dec_clock x))Rx eq_refl)|]]].
exact(Ylk6 bs y x _ Wx(Ylk7 bs x(set_locals ls(dec_clock x))eq_refl)). }
assert(Wor:forall e c x args b ls rt,reached indexb y preb e ->mapped e ->Y36 bs buf e ->way bs y e ->lreach preb e c x ->YJ c(strlit "ws_get_storage")args ->QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->b=worldb/\reached indexb y worldb(set_locals ls(dec_clock x)) /\mapped x/\Yljz(set_locals ls(dec_clock x)) /\way bs y(set_locals ls(dec_clock x))).
{ intros e c x args b ls rt Re Me Rd We L Here En;destruct(YlkA bs buf e c x args Me Rd L Here)as(Mx&Sx&Ax&Wx).
pose proof(body_is _ _ _ _ _ _ _(proj1 Mx)Tw En)as ->;split;[reflexivity|].
split;[exact(QcK.Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Re(Y8 _ _ _ _ L))Here En)|split;[exact Mx|split]].
- exact(Ylk0 x(set_locals ls(dec_clock x))(Ylk1 bs x Mx Sx Ax)eq_refl).
- exact(Ylk6 bs y e _ We(Ylk6 bs e x _ Wx(Ylk7 bs x(set_locals ls(dec_clock x))eq_refl))). }
exists bs;split;[destruct R as((hp&r&_&_&Bs&_) &_);exact Bs|split;[exact(proj2 R)|split]].
- intros w At.
destruct(Yh9 world_mark get_mark YlPH world_closed indexb y _ w(proj1 M)S1 At(proj1 world_scopes))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold get_mark in N;cbn[Qoj.in_list existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
destruct(Pre _ _ _ _ _ _ L Here En)as(-> &Re&Mx&Rx&Wx).
destruct(Yh9 world_mark world_only YlPH world_closed preb(set_locals ls(dec_clock x))_ w(proj1 Mx)S2 In(proj1 world_scopes))as(f&c2&x2&args2&b2&l2&r2&N2&L2&Here2&En2&In2).
unfold world_only in N2;apply bool_decide_spec in N2;subst f.
destruct(Wor(set_locals ls(dec_clock x))_ _ _ _ _ _ Re Mx Rx Wx L2 Here2 En2)as(-> &_&Mx2&Wr&Ww).
pose proof(Yor worldb(set_locals l2(dec_clock x2))w(proj1(proj2 world_scopes))(proj1 world_scopes)(proj1 Mx2)In2)as ->.
exact(conj Wr Ww).
- intros u At;destruct QdcW.mark_scopes as(Mk&_).
destruct(Yh9 QdcW.decode_mark get_mark QdcW.Y7p QdcW.mark_closed indexb y _ u(proj1 M)S3 At Mk)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold get_mark in N;cbn[Qoj.in_list existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
destruct(Pre _ _ _ _ _ _ L Here En)as(-> &Re&Mx&Rx&Wx).
destruct(Yh9 QdcW.decode_mark world_only QdcW.Y7p QdcW.mark_closed preb(set_locals ls(dec_clock x))_ u(proj1 Mx)S4 In Mk)as(f&c2&x2&args2&b2&l2&r2&N2&L2&Here2&En2&In2).
unfold world_only in N2;apply bool_decide_spec in N2;subst f.
destruct(Wor(set_locals ls(dec_clock x))_ _ _ _ _ _ Re Mx Rx Wx L2 Here2 En2)as(-> &Rw&_&Wr&_).
exists(set_locals l2(dec_clock x2));split;[exact Rw|split;[exact Wr|exact In2]].
Qed.
End Way.
  Lemma YlkC:exists d1 s1 a1 q1,worldb=DecCall d1 s1(strlit "ws_storage_root_of")a1 q1/\QdDo.mentions(strlit "ws_storage_root_of")q1=false.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Lemma YlkD:exists d1 s1 a1 q1,rootb=DecCall d1 s1(strlit "ws_get_account_optional")a1 q1/\QdDo.mentions(strlit "ws_get_account_optional")q1=false.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Section Leaves.
Context {F:Type}.
Variables start:state 64 F.
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma YlkE p f g args d1 s1 a1 q1(w:state 64 F)c x:p=DecCall d1 s1 f a1 q1 ->QdDo.mentions f q1=false ->g=f ->lreach p w c x ->YJ c g args ->x=w.
Proof.
intros ->No ->L Here;destruct(Qkm.Yfy _ _ _ _ _ _ _ _ L)as[(_&E)|(b1&l1&r1&v1&z1&_&_&_&_&Rest)];[exact E|exfalso].
rewrite(QdDo.Y5N _ _ _ _ _ _ Rest Here)in No;discriminate No.
Qed.
Theorem world_leaves w u:reached QG.entry_call start worldb w ->Yljz w ->reached worldb w leafb u ->QdbB.YlHU u.
Proof.
intros Rw(_&top&lo&hi&I&Al&Hi)At;destruct QdcW.mark_scopes as(Mk&_&_&Sr&So);destruct Ylk2 as(_&_&_&_&Sw);destruct Ylk5 as(_&_&Tr&To&_).
pose proof(path_mapped _ _ _ _ M Rw)as Mw;pose proof(reached_trans _ _ _ _ _ _ Rw At)as Au.
destruct(Yh9 QdcW.decode_mark _ QdcW.Y7p QdcW.mark_closed worldb w _ u(proj1 Mw)Sw At Mk)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply QdcW.one_name in N;subst f.
destruct YlkC as(d1&s1&a1&q1&Hw&No);pose proof(YlkE worldb _ _ _ _ _ _ _ w c x Hw No eq_refl L Here)as ->.
pose proof(body_is _ _ _ _ _ _ _(proj1 Mw)Tr En)as ->.
destruct(Yh9 QdcW.decode_mark _ QdcW.Y7p QdcW.mark_closed rootb(set_locals ls(dec_clock w))_ u(proj1 Mw)Sr In Mk)as(f&c2&x2&args2&b2&l2&r2&N2&L2&Here2&En2&In2).
apply QdcW.one_name in N2;subst f.
destruct YlkD as(d2&s2&a2&q2&Hr&No2);pose proof(YlkE rootb _ _ _ _ _ _ _(set_locals ls(dec_clock w))c2 x2 Hr No2 eq_refl L2 Here2)as ->.
pose proof(body_is(set_locals ls(dec_clock w))_ _ _ _ _ _(proj1 Mw)To En2)as ->.
set(e:=set_locals l2(dec_clock(set_locals ls(dec_clock w))))in*.
assert(Me:mapped e)by exact Mw.
destruct(Yh9 QdcW.decode_mark _ QdcW.Y7p QdcW.mark_closed optionalb e _ u(proj1 Me)So In2 Mk)as(f&c3&x3&args3&b3&l3&r3&N3&L3&Here3&En3&In3).
apply QdcW.one_name in N3;subst f.
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ L3))as Mx.
assert(D:exists ps r0,FLOOKUP Yi QdcV.YlKD=Some(ps,(leafb,r0)))by(vm_compute;do 2 eexists;reflexivity).
pose proof(body_is _ _ _ _ _ _ _(proj1 Mx)D En3)as ->.
pose proof(QdcW.YlKI(set_locals l3(dec_clock x3))u(proj1 Mx)In3)as ->.
assert(Ie:YgGl e lo hi)by(intros en out present ptr len Fr;exact(I en out present ptr len Fr)).
exact(QdcV.YlKF e e c3 x3 args3 leafb l3 r3 lo hi top Me Ie Al Hi L3 Here3 En3(QdcW.decoder_arenas start _ M Base U P Au)).
Qed.
End Leaves.
  Theorem YlkF:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall y,reached QG.entry_call start indexb y ->YSf y ->YlRp y ->Y97 y ->Y7z indexb y/\(forall w,reached indexb y worldb w ->leaf_here w) /\QdjE.YlSm indexb y/\ forall bs,FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs) ->forall w,reached indexb y worldb w ->way bs y w).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Qdvd.Yljs))).
intros input ctxt s0 k(D& (M&Sites&_) &Ex)start y Ry Facts Ord Sl.
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as(U&P).
pose proof(path_mapped _ _ _ _ M Ry)as My.
destruct(YlkB y My Facts Ord Sl)as(bs&Bs&_&Worlds&Leaves).
split;[exact(Ex y Ry(proj1 My))|split;[intros w Rw;exact(proj1(proj1(Worlds w Rw)))|split]].
- intros u Ru _;destruct(Leaves u Ru)as(w&Rw&Wr&In).
exact(world_leaves start M Base U P w u(reached_trans _ _ _ _ _ _ Ry Rw)Wr In).
- intros b Hb w Rw;assert(b=bs)as ->by(rewrite Bs in Hb;injection Hb as ->;reflexivity);exact(proj2(Worlds w Rw)).
Qed.
End Qdve.
Module Qdvf.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qan FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2.
Import QpX Qn4 QcJ QfI Qn8 Qad QgZ Qbp QT Qq6 QhO.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import asm.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import panProps.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qan Qa2 QmB Qbp QaP Qjv QgZ.
Import QT Qil Qaa QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng QN.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QuX QpQ QcvK Qd7J QcG.
Import Base Classical.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QN Qad.
Import QdcX Qat.
Import Qddq Qad QaQ Q23 QaWd QaWc.
Import Qdds QJe QdbD IRTansyEdgeDecoderExtras.
Import QAr Qr9 QaSw Qaa.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import words.
Import lemmas.
Import asm.
Import panSem.
Import panProps.
Import extra.
Import list.
Import Classical.
Import words alignment.
Import alist.
Import finite_map alist.
Import alignment.
Import option.
Import list rich_list.
Import pan_commonProps.
Import Base.
Import QaWe QaWc QaWd Qhe QpQ Qc1 QcB Qan Qde8 Qdve.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlkG(ws tab a:word 64):Prop:=a=(ws+n2w 24)%w \/(w2n ws+40<=w2n a/\w2n a+8<=w2n tab).
Definition YlkH {F}(s:state 64 F)(ws tab child:word 64)kinds live:Prop:=memory s(ws+n2w 24)%w=panSem.Word child/\holds(Ylx kinds live)(memory s) /\YfX live child/\ (forall n,live n ->w2n ws+40<=w2n n/\w2n n+Yc6(kinds n)<=w2n tab) /\ (forall a b,live a ->live b ->a<>b ->w2n a+Yc6(kinds a)<=w2n b \/w2n b+Yc6(kinds b)<=w2n a) /\ YlHl(memory s)kinds live.
Definition YlkI {F}(s:state 64 F)(ws tab:word 64)lo hi:Prop:=exists bound kinds live child,memory s(ws+n2w 24)%w=panSem.Word child/\w2n bound<=w2n tab/\Ykp s bound lo hi kinds live/\ YEj 0(w2n ws+40)kinds live/\YfX live child/\hi<=w2n ws.
  Definition slab_kept {F}(start s:state 64 F)(ws bs tab:word 64):Prop:=w2n ws+40<=w2n tab/\w2n tab+88<=w2n bs/\(forall a:word 64,w2n ws<=w2n a ->Yc1 start a/\88<=w2n a) /\ (exists child kinds live,YlkH s ws tab child kinds live) /\exists lo hi,YlkI s ws tab lo hi.
Section Carry.
Context {F:Type}.
Implicit Types s t start:state 64 F.
Lemma YlkJ s t ws tab child kinds live:YlkH s ws tab child kinds live ->(forall a,YlkG ws tab a ->memory t a=memory s a) ->YlkH t ws tab child kinds live.
Proof.
intros(C&G&Lc&Fit&Sep&Edge)K;pose proof(w2n_lt tab)as T.
assert(In:forall n(a:word 64),live n ->w2n n<=w2n a ->w2n a+8<=w2n n+Yc6(kinds n) ->memory t a=memory s a).
{ intros n a Lv A B;destruct(Fit n Lv)as(F1&F2);apply K;right;lia. }
split;[rewrite K by(left;reflexivity);exact C|split;[|split;[exact Lc|split;[exact Fit|split;[exact Sep|]]]]].
- apply(holds_local _(memory s)(memory t));[|exact G].
intros a(n&Lv&At);destruct(Fit n Lv)as(F1&F2).
destruct(YlBV kinds live tab a n Lv F2 At)as(X&Y);apply K;right;lia.
- intros x Lx Kx;pose proof(proj2(Fit x Lx))as Fx;rewrite Kx in Fx;cbn[Yc6]in Fx.
assert(Ex:memory t(x+n2w 48)%w=memory s(x+n2w 48)%w).
{ apply(In x _ Lx);rewrite Yq by lia;[lia|rewrite Kx;cbn[Yc6];lia]. }
rewrite Ex;destruct(Edge x Lx Kx)as[Z|(Lv&Tag)];[left;exact Z|right;split;[exact Lv|]].
set(c:=theWord(memory s(x+n2w 48)%w))in*;pose proof(YkQ(kinds c))as Mc.
rewrite(In c c Lv ltac:(lia)ltac:(lia));exact Tag.
Qed.
Lemma YlkK s t ws tab lo hi:YlkI s ws tab lo hi ->(forall a,YlkG ws tab a ->memory t a=memory s a) ->YlkI t ws tab lo hi.
Proof.
intros(bound&kinds&live&child&C&Bt&Fo&Sep&Lc&Hi)K.
exists bound,kinds,live,child;split;[rewrite K by(left;reflexivity);exact C|split;[exact Bt|split;[|exact(conj Sep(conj Lc Hi))]]].
apply(Ycn5 s t bound(w2n ws+40)lo hi kinds live Fo Sep).
intros a Above Below;apply K;right;lia.
Qed.
Theorem YlkL start s t ws bs tab:slab_kept start s ws bs tab ->(forall a,YlkG ws tab a ->memory t a=memory s a) ->slab_kept start t ws bs tab.
Proof.
intros(R&E&Low& (child&kinds&live&Ed) &lo&hi&Va)K.
split;[exact R|split;[exact E|split;[exact Low|split;[exists child,kinds,live;exact(YlkJ s t _ _ _ _ _ Ed K)|exists lo,hi;exact(YlkK s t _ _ _ _ Va K)]]]].
Qed.
    Lemma YlkM start s ws bs tab child kinds live:edge_facts s ws tab child kinds live ->w2n tab+88<=w2n bs ->Ycm s ws bs -> (forall a:word 64,w2n ws<=w2n a ->Yc1 start a/\88<=w2n a) ->slab_kept start s ws bs tab.
Proof.
intros(C32&C24&R&G&Lc&Fit&Sep&Ed)E(lo&hi&_&tab' &bound&k2&l2&c2&C' &_&Bt& (A1&_&A3&A4&A5&A6))Low.
rewrite C32 in C';injection C' as<-.
split;[exact R|split;[exact E|split;[exact Low|split]]].
- exists child,kinds,live;split;[exact C24|split;[exact G|split;[exact Lc|split;[|exact(conj Sep Ed)]]]].
intros n Ln;pose proof(Fit n Ln);lia.
- exists lo,hi,bound,k2,l2,c2;exact(conj A1(conj Bt(conj A3(conj A4(conj A5 A6))))).
Qed.
  Theorem YlkN start s ws bs tab nib:slab_kept start s ws bs tab ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->Yb5 s YcZ YcY YG ->w2n bs<=w2n Yy ->w2n YG<=w2n ws ->w2n nib+64<=w2n ws ->Y97 s.
Proof.
intros(R&E&_& (child&kinds&live&C&G&Lc&Fit&Sep&Ed) &lo&hi&Va)Ws Bs Nib Sc Lim Fr Nl;pose proof(w2n_lt bs)as T.
exists bs;split;[exact Bs|].
exists ws,child,nib,kinds,live,lo,hi;split;[|split;[|destruct Va as(? & ? & ? & ? &_&_&_&_&_&Hi);exact Hi]].
- split;[exact Ws|split;[exact Nib|split;[exact Sc|split;[exact C|split;[exact G|]]]]].
split;[exact(conj Lc Ed)|split;[intros n Ln;pose proof(Fit n Ln);lia|split;[exact Sep|]]].
split;[lia|split;[exact Lim|exact(conj Fr Nl)]].
- intros t Al Wt K.
assert(Vt:YlkI t ws tab lo hi).
{ refine(YlkK s t ws tab lo hi Va _);intros a[->|(A&B)];apply K;try rewrite Yq by lia;lia. }
destruct Vt as(bound&k2&l2&c2&A1&Bt&A3&A4&A5&_).
exists bound,k2,l2,c2;split;[rewrite Wt;exact Ws|split;[exact A1|split;[|exact(conj A3(conj A4 A5))]]].
destruct Al as(hp&H&Up&Hl);exists hp;split;[exact H|split;[lia|exact Hl]].
Qed.
End Carry.
End Qdvf.
Module Qdvg.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qan FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2.
Import QpX Qn4 QcJ QfI Qn8 Qad QgZ Qbp QT Qq6 QhO.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import asm.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import panProps.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qan Qa2 Qbp QaP Qjv QgZ.
Import QT Qil Qaa QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab Qng QN.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QuX QcvK Qd7J QcG.
Import Base Classical.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QJ QN Qad.
Import QdcX Qat.
Import Qddq Qad QaQ Q23 QaWd.
Import Qdds QJe QdbD IRTansyEdgeDecoderExtras.
Import QAr Qaa.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import words.
Import lemmas.
Import asm.
Import panSem.
Import panProps.
Import extra.
Import list.
Import Classical.
Import words alignment.
Import alist.
Import finite_map alist.
Import alignment.
Import option.
Import list rich_list.
Import pan_commonProps.
Import Base.
Import QaWd Qc1 QcB Qan Qde8 Qdve.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
Import Qdvf.
  Definition YlkO {F}(start s:state 64 F):Prop:=exists ws bs tab nib,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals s)YaF=Some(ValWord nib) /\Yb5 s YcZ YcY YG/\ w2n bs<=w2n Yy/\w2n YG<=w2n ws/\w2n nib+64<=w2n ws/\ memory s(ws+n2w 32)%w=panSem.Word tab/\slab_kept start s ws bs tab.
Section Mid.
Context {F:Type}.
Implicit Types s y start:state 64 F.
  Theorem YlkP start s y:YlkO start s -> (forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals y)k=FLOOKUP(globals s)k) -> (forall ws tab,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->memory s(ws+n2w 32)%w=panSem.Word tab ->forall a:word 64,w2n a+8<=w2n tab ->w2n YG<=w2n a -> (forall nib,FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory y a=memory s a) ->Y97 y.
Proof.
intros(ws&bs&tab&nib&Ws&Bs&Nib& (K1&K2&K3) &Lim&Fr&Nl&C32&Sl)G K;pose proof(w2n_lt tab)as T.
pose proof(proj1 Sl)as R.
assert(Up:forall a:word 64,YlkG ws tab a ->w2n ws<=w2n a/\w2n a+8<=w2n tab).
{ intros a[->|(A&B)];[rewrite Yq by lia;lia|lia]. }
refine(YlkN start y ws bs tab nib(YlkL start s y ws bs tab Sl _)_ _ _ _ Lim Fr Nl).
- intros a A;destruct(Up a A)as(A1&A2);apply(K ws tab Ws C32 a A2);[lia|].
intros m Hm;rewrite Nib in Hm;injection Hm as<-;lia.
- rewrite G by(cbn;tauto);exact Ws.
- rewrite G by(cbn;tauto);exact Bs.
- rewrite G by(cbn;tauto);exact Nib.
- split;[rewrite G by(cbn;tauto);exact K1|split;[rewrite G by(cbn;tauto);exact K2|exact K3]].
Qed.
End Mid.
End Qdvg.
Module Qdvh.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qa7 Qa3C Qa3D QZ.
Open Scope N_scope.
Import Qdh QJ QaM Qda QdtK QRq Qak QbY Qay Qao QG QdtN Qaf QQ QY QU.
Local Opaque evaluate Yi.
Import QdtQ.
Import Parameters.
Import QdtR QdtS QdtT QPM QaU Qai.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
Definition live_inputs:=forall st entry z ret bo a b settled pay last out gas left bank fee delta floor,reached QG.entry_call start YdC st ->reached YdC st Yae entry ->evaluate(Yae,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->counters entry bo a b ->w2n a<=limit ->w2n b<=limit ->reached Yae entry(Yadg charge_tail)pay ->evaluate(Yadg charge_tail,pay)=(Some(panSem.Return ret),last) ->reached Yae entry Yao5 settled ->Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->Yl settled out 0=panSem.Word left ->Yl settled out 56=panSem.Word bank ->Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->Ya pay(strlit "out")out ->Yl pay out 72=panSem.Word delta ->eval pay(RField 1(loc "intrinsic"))=Some(ValWord fee) ->eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->exists intrinsic regular,counters pay bo a b/\YlgA limit a b gas/\ w2n intrinsic<=w2n gas/\w2n regular<=w2n intrinsic/\w2n regular<=16777216/\ w2n floor<=Ylg9 gas/\on_return gas left bank intrinsic regular fee delta/\ debit st(w2n(Yadl gas intrinsic regular)-w2n left).
Definition YlkQ:=forall entry z ret pay last v fin bo a b,reached QG.entry_call start Yae entry ->evaluate(Yae,entry)=(Some(panSem.Return ret),z) ->2<=clock z ->reached Yae entry(Yadg charge_tail)pay ->evaluate(Yadg charge_tail,pay)=(Some(panSem.Return ret),last) ->reached(Yadg charge_tail)pay charge_tail v ->evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->counters v bo a b ->counters z bo a b.
Theorem live_iteration:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->limit<=200000000 ->YlkQ ->live_inputs ->forall s t fuel,funded limit s fuel ->reached QG.entry_call start YdC(dec_clock s) ->evaluate(YdC,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ funded limit t(fuel-used).
Proof.
intros M Base Prior Saved Cap Post Inputs s t fuel(bo&a&b&Old&La&Lb&R)Row E Time.
destruct(Yaz YA YdC(dec_clock s))as(k&W).
destruct(YlgP _ _ _ _ _ M Base Prior Saved Row(N.le_0_l _)E W)as(entry&z&ret&Hit&Run&Keep&EndMem).
pose proof(YaP _ _ _ _ Hit)as Tz;rewrite E,Run in Tz;change(clock t<=clock z)in Tz.
assert(Live:2<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Row Hit)as At.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YlgN _ _ _ Run)as(settled&pay&last&out&gas&left&bank&fee&delta&Rset&G&O&L&B&P&Gross&Op&Delta&Fee&State&Body).
pose proof(YN _ _ C _ _ P)as Cp.
destruct(Yao7 _ _ _ Cp Body)as(sg&floor&_&Floor).
destruct(Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row Hit Run Live(proj2(Keep bo a b)Old)La Lb P Body Rset G O L B Gross Op Delta Fee Floor)as(intrinsic&regular&Pair&Room&Paid&Part&Reg&Min&Bank&D).
destruct(YlgG _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap Room Paid Part Reg Min(YlgO _ _ _ _ _ _ _ Bank)Cp Pair Gross State Floor Body)as(v&fin&x&y&Next&End&After&Small&X&Y&Sum).
exists(w2n(Yadl gas intrinsic regular)-w2n left);split;[exact Small|split;[lia|split;[exact D|]]].
exists bo,x,y;split;[|split;[exact X|split;[exact Y|lia]]].
unfold counters,Yl;rewrite(f_equal fst EndMem:memory t=memory z),(f_equal snd EndMem:globals t=globals z).
exact(Post _ _ _ _ _ _ _ _ _ _ At Run Live P Body Next End After).
Qed.
End LocalCharge.
End Qdvh.
Module Qdvi.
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
Import alignment.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBc QWA QahY QYy QZy Q6w Q4C QUS Q0q QXH QGS QJm Qx9 QSb Qqg Qd7N QcHN QcmH QaYF Q3p Q38 QY6 Q0x Q4k QTg Q4y QXz Q5R Q4z QTV QhK QlZ QoQ QLN Q4v QvG Q0s QJ3 QDo Qcro Qcsz Qcrl Q1K ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr4 Qcr6 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qaem QcXj ReceiptHistoryRelocationStep Qcr3 Q92 Qcqz Qcr5 Qcrn QavI Qb86 QbaI Qt5 Qqh QvP QUY Qyj QSB Qcn3 Q8k QlT Qcne QFF QeN QAW QEc QFu QET Q7S QcsJ QcJ Qd1Q QsG Qd14 Qd11 QUV QG2 Qxb QPM QHj QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1M Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 QbCq QbCu QbCt QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QV0 QEx QR7 Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QfS Qpy QMs QKr Q1c QaP QK4 QCO QmZ MessageFields QIY QbM QSF Qbp Qhl QR6 Qgk QaCs QhI QiB Qlc QaMx QZJ QarB Q9K QaT QtK QEM QbIs QhA QpI ProtectedGlobal Qat Qa9 Qmv QgV QcG QJs Qas QcDi QaX Qqb Qr7 QiN Qap FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QvR QkO QpM Qa7 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr Q8O QeQ QiZ Qdc QaM Qak Qby QVk QyN Qe0 QcK Qjy QbF QbY QpE SiteTracker Qab QaN5 Qa3 QaH QeG Qa2 QT QN QJ Qgr QmN QdF7 QdF5 Qsj.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFv.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yae=Some YyD.
Proof. vm_compute;reflexivity. Qed.
End Qdvi.
Module Qdvj.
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
Import alignment.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Base.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import HostMemory.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import pan_commonProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Submission.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import ZArith.
Import Classical.
Import Ast GasLimit.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QbBc QWA QahY QYy QZy Q6w Q4C QUS Q0q QXH QGS QJm Qx9 QSb Qqg Qd7N QcHN QcmH QaYF Q3p Q38 QY6 Q0x Q4k QTg Q4y QXz Q5R Q4z QTV QhK QlZ QoQ QLN Q4v QvG Q0s QJ3 QDo Qcro Qcsz Qcrl Q1K ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr4 Qcr6 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 Qaem QcXj ReceiptHistoryRelocationStep Qcr3 Q92 Qcqz Qcr5 Qcrn QavI Qb86 QbaI Qt5 Qqh QvP QUY Qyj QSB Qcn3 Q8k QlT Qcne QFF QeN QAW QEc QFu QET Q7S QcsJ QcJ Qd1Q QsG Qd14 Qd11 QUV QG2 Qxb QPM QHj QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1M Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 QbCq QbCu QbCt QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QV0 QEx QR7 Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QfS Qpy QMs QKr Q1c QaP QK4 QCO QmZ MessageFields QIY QbM QSF Qbp Qhl QR6 Qgk QaCs QhI QiB Qlc QaMx QZJ QarB Q9K QaT QtK QEM QbIs QhA QpI ProtectedGlobal Qat Qa9 Qmv QgV QcG QJs Qas QcDi QaX Qqb Qr7 QiN Qap FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QvR QkO QpM Qa7 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr Q8O QeQ QiZ Qdc QaM Qak Qby QVk QyN Qe0 QcK Qjy QbF QbY QpE SiteTracker Qab QaN5 Qa3 QaH QeG Qa2 QT QN QJ Qgr QmN QdF7 QdF5 Qsj.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QdFv.
Local Example low_index_path:prefix_target(encoder_mark false)[strlit "index"]Yae=Some YyD.
Proof. vm_compute;reflexivity. Qed.
End Qdvj.
Module Qdvk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qa7 Qa3C Qa3D.
Open Scope N_scope.
Import QJ QaM QbY.
Local Opaque evaluate Yi.
Import Parameters.
Import GasLimit.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F ->N ->Prop).
End LocalCharge.
End Qdvk.
