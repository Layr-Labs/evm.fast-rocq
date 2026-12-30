From Candidate Require Import ProofBatch0039 ProofBatch0047 ProofBatch0068 ProofBatch0069 ProofBatch0067 ProofBatch0070 ProofBatch0090 ProofBatch0054 ProofBatch0040 ProofBatch0046 ProofBatch0055 ProofBatch0056 ProofBatch0053 ProofBatch0049 ProofBatch0002 ProofBatch0071 ProofBatch0012 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0018 ProofBatch0035 ProofBatch0003 ProofBatch0037 ProofBatch0025 ProofBatch0024 ProofBatch0034 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0051 ProofBatch0013 ProofBatch0005 ProofBatch0137 ProofBatch0104 ProofBatch0105 ProofBatch0114 ProofBatch0115 ProofBatch0079 ProofBatch0060 ProofBatch0111 ProofBatch0001 ProofBatch0023 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0026 ProofBatch0000 ProofBatch0007 ProofBatch0006 ProofBatch0021 ProofBatch0075 ProofBatch0061 ProofBatch0073 ProofBatch0077 ProofBatch0045 ProofBatch0032 ProofBatch0065 ProofBatch0076 ProofBatch0085 ProofBatch0093 ProofBatch0078 ProofBatch0125 ProofBatch0044 ProofBatch0020 ProofBatch0095 ProofBatch0126 ProofBatch0091 ProofBatch0062 ProofBatch0138 ProofBatch0057 ProofBatch0072 ProofBatch0132 ProofBatch0080 ProofBatch0134 ProofBatch0066 ProofBatch0130 ProofBatch0103 ProofBatch0112 ProofBatch0063 ProofBatch0120 ProofBatch0131 ProofBatch0129 ProofBatch0113 ProofBatch0074 ProofBatch0041 ProofBatch0059 ProofBatch0089 ProofBatch0119 ProofBatch0009 ProofBatch0004 ProofBatch0017 ProofBatch0133 ProofBatch0058 ProofBatch0064 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0118 ProofBatch0127 ProofBatch0124 ProofBatch0087 ProofBatch0123 ProofBatch0092 ProofBatch0099 ProofBatch0081 ProofBatch0084 ProofBatch0082 ProofBatch0083 ProofBatch0019 ProofBatch0088 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0106 ProofBatch0121 ProofBatch0086 ProofBatch0097 ProofBatch0116 ProofBatch0117 ProofBatch0122 ProofBatch0128 ProofBatch0136 ProofBatch0094 ProofBatch0102 ProofBatch0096.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
Module Qcoa.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QgT QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 QwC Qls QnM QrD QdW Qk4 Qfd Qig Qd8 Qb9 QcI Qea Q15 Qgr QQu QRj Q1B QVV QFR QYz QPp QcoS Qkm Qyb Qb8x.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Definition Yj2y:=[strlit "ws";strlit "bal_accounts";Yag false;Yag true].
Example entry_loop_keys:forallb(fun k=>forallb(Qag.entry_ok k Yj1k)(functions guestAst) &&keeps_key k Yj1k(While withdrawal_guard withdrawal_iteration))Yj2y=true.
Proof. vm_compute;reflexivity. Qed.
Example entry_fresh_keys:forallb(fun k=>forallb(Qag.entry_ok k fresh_member)(functions guestAst) &&keeps_key k fresh_member Qc2.fresh_tx_call)Yj2y=true.
Proof. vm_compute;reflexivity. Qed.
Lemma row_member {F}(s:state 64 F)bs specs xs row:List.Forall2(YaR s bs)specs xs ->List.In row specs ->exists r,List.In r xs/\YaR s bs row r.
Proof. intros All;induction All as[|x y l k Rep _ IH];[intros[]|intros[<-|I]];[exists y;split;[left;reflexivity|exact Rep]|destruct(IH I)as(r&J&P);exists r;split;[right;exact J|exact P]]. Qed.
Example Yh2D:forallb(fun row=>record_offset row+8<=?80)block_rows=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yj2z input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->YbR u bo arr pl rows n bs cell ->YdW start u bs arr ->YcG u bs ->Yih u(YcS(YhZ u)) ->(forall buf,FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) ->YhZ u buf 64) ->exists en fin idx w buf pins directory floor,reached Yi1 u withdrawal_merge en/\evaluate(withdrawal_merge,en)=(None,fin) /\
Yl v=Yl fin/\lower<=clock fin/\w_bs w=bs/\
Yiwi start en bo arr idx w pl rows n buf cell pins nibu directory floor/\
Yiwt en arr w pl rows n bo buf cell nibu directory floor/\
FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) /\(forall world item,YaC en world item ->YaC u world item) /\
(forall area,Yih u(YcS area) ->Yn6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor(YcS area(w_ts w))) /\
w_buf w=YE(w_bs w) /\Yo u(w_ts w) /\aligned 3(w_ts w) /\memaddrs en=memaddrs u/\be en=be u/\
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals en)key=FLOOKUP(globals u)key) /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bs+80 ->memory en a=memory u a) /\
(forall row r,List.In row block_rows ->YaR u bs row r ->YaB u(w_ts w)r ->Yiw1(YZ r)(memory u)en) /\
forall Z:word 64->N->Prop,(forall b k,Z b k ->w2n bs+80<=w2n b/\24<=k/\w2n b+k<=w2n(w_ts w) /\YV(w_log w)YJ b k) ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u(w_ts w)r ->Yaw Z r) ->Yiw1 Z(memory u)en/\
forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw Z r.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU CacheU LinkU SeedU BufU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(YSy YeaN Yi1 start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0&out&_&Out&_&CallSite).
pose proof Whole as Run0.
destruct(YbE _ _ _ _ _ Run0 Logic.I)as(vs&pc&ls&sh&rv&t&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in*end.
assert(AtBody:reached Yi1 u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(YkH _ _ _ _ Whole)]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyU u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
destruct(YaD Qc2.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yg2C start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid lower M Base Fresh U P Cut0 New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s(match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YP _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yal _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yal _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yal _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfT(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
destruct(YaD withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeG1 start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yar _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YEh mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDl mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1z b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y45 bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(MergeSite:reached wb s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s(panLang.Return(panLang.Const(n2w 0)))fin)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(Complete:Yg1z en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2N bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(We:Yg1t suffix stop en bo arr idx w).
{ apply(Yg2A suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6b en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)YbC=Some(ValWord keybuf))by(rewrite(YeCr s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y9a en bo arr idx w Wen(YNP input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(CacheS:YdW start s bs arr)by(change(YdW start(Yl u)bs arr);exact CacheU).
pose proof(YyU u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS0.
pose proof W as(hm&_&_&_&Hmid&_).
assert(Heaps:w2n base<=w2n hm)by(rewrite Ts;pose proof W as(hm' &_&_&_&Hmid' &_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&R1&R2&R3&R4&_);unfold Yo in Hmid';rewrite Hmid in Hmid';injection Hmid' as<-;lia).
assert(World:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by exact(Yar _ _(proj1 YiLz)(Qc2.fresh_tx_call,s)(YP _ _(proj1 M)_ _ Fresh)(proj2 YiLz)_ mid New).
destruct(YiwY start s mid bs pl rows n bo arr cell base hm CatS0 ltac:(rewrite Eq in*;lia)H Hmid Heaps Dom Byte World(fun a L E _=>Older a L E)CacheS)as(world&item&Cm&Over).
rewrite Eq,Ts in Cm.
assert(Cb:YiwL start b(w_bs w)arr(w_ts w)hm world item)by exact Cm.
destruct(YiwN mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)Group)as(six&index&SplitM).
assert(Split:YiwM b(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)six index)by exact SplitM.
pose proof(proj1(proj2 Cm))as Work.
assert(WBase:sourceBase<=w2n world)by(pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
assert(LogBs:w2n(w_bs w)<=w2n(w_log w)).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Kl&_);rewrite Key,<-Eq in Kl;rewrite<-Eq;lia. }
set(X:=YiwK world(w_bs w)item six).
pose proof(YiwP start b bo arr idx w pl rows n(BuilderKeyBuffer keybuf)hm world item six index Wb LogBs WBase Split Cb)as Kept0.
assert(WorldBs:w2n world<=w2n(w_bs w)).
{ destruct Cm as(_&_& (_&_&_&Room&_) & (lo&hi&_&tab&_&_&_&_&_&Edge&_) &_).
destruct Kept0 as(_&_&hz&_&_&_&_&FitX&_).
destruct(FitX world(w2n(w_bs w)-w2n world)ltac:(left;split;reflexivity))as(_&Z&_);lia. }
assert(XF0:forall q len,X q len ->w2n world<=w2n q).
{ intros q len[(-> &_)|[(-> &_)|[Seg|(r&In&Seg)]]];[lia|exact WorldBs|exact(Over q len Seg)|].
destruct SplitM as(hs&fr&_&_&_&_&_&Gs).
assert(Rin:List.In r((six++[index])++fr))by(apply in_or_app;left;apply in_or_app;left;exact In).
pose proof(proj1(Yde mid hs r q len(proj1(proj1 Gs r Rin))Seg))as RowLow.
pose proof(proj1(proj1(proj1 Gs r Rin)))as RowBase.
pose proof(proj2(proj1 Gs r Rin)(n2w 88)(w2n(w_bs w)+80-88) (Yx r)88)as Apart.
assert(Own:Ydo(Ybq(w_bs w)pl rows n(w_log w)bo arr(BuilderKeyBuffer keybuf)(w_ts w))(w_ts w)(n2w 88)(w2n(w_bs w)+80-88))by(left;unfold Ybq;auto 12).
specialize(Apart Own ltac:(left;split;reflexivity));unfold YV in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold sourceBase in RowBase;lia. }
 
assert(LiveS:exists hs,YaC s world item/\YbX s hs world item).
{ destruct CacheS as(hs&ws1&it1&Hs&Wk1&Wc1&_).
destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call M Base eq_refl Fresh)as(h9&Hs9&_&Hi9&Al9).
unfold Yo in Hs,Hs9;rewrite Hs in Hs9;injection Hs9 as<-.
pose proof Cm as(_&_& (Wn2& (_&Sl2) &_&Rm2&Rd2) &_&Tp2&_).
pose proof Wc1 as(Wn1& (_&Sl1) &_&Rm1&Rd1).
rewrite World,Wn1 in Wn2;injection Wn2 as ->.
assert(Cells:forall q p len cx,YaB s hs q ->YZ q p len ->YB p len cx ->memory mid cx=memory s cx).
{ intros q p len cx Rq Sq Ca;pose proof(Yde s hs q p len Rq Sq);destruct Rq as(Lq&_&Wq&Cq).
pose proof(Yhi _ _ _ _ _ _ Cq Lq Wq p len Sq);unfold Yo in Hs,H;rewrite H in Hs;injection Hs as<-;unfold YB in Ca;apply Older;lia. }
assert(Rd3:YaB mid hm it1).
{ pose proof Rd1 as(Lq&Wq&Dq&Cq);split;[exact Lq|split;[exact Wq|split;[exact Dq|]]].
refine(YfL s mid hs hm _ _ _ _ _ Cq _ Wq eq_refl Dom Byte _).
- unfold Yo in Hs,H;rewrite H in Hs;injection Hs as<-;exact Heaps.
- intros p len cx Sq Ca;exact(Cells it1 p len cx Rd1 Sq Ca). }
assert(Sl3:Yj mid world 32=panSem.Word(Yx it1)).
{ rewrite<-Sl1;unfold Yj;pose proof(Yde s hs it1(Yx it1)88 Rd1 ltac:(left;split;reflexivity)).
pose proof(proj1 Wk1)as Z;change(2701132496<=w2n world)in Z.
unfold Yo in Hs,H;rewrite H in Hs;injection Hs as<-;pose proof(w2n_lt base).
apply Older;rewrite Yq by lia;lia. }
rewrite Sl3 in Sl2;injection Sl2 as Sl2.
assert(it1=item)by exact(Ya8 mid hm hm it1 item(YaQ _ _ _ Rd3)(YaQ _ _ _ Rd2)Sl2).
subst it1;exists hs;split;[|exact Wc1].
exists hs;split;[exact Hs|split;[exact Al9|split;[exact Hi9|split;[|exact Wc1]]]].
pose proof(proj1 Wk1);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
destruct LiveS as(hs&LiveS&_).
assert(LiveU:YaC u world item)by exact LiveS.
set(area:=YhZ u).
assert(SeedS:Yih s(YcS area))by exact(Yj1o u s(YcS area)eq_refl SeedU).
assert(Gm:Ya1 mid bs pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf))by(rewrite Eq;exact Group).
assert(Cm0:withdrawal_scan_catalog mid bs pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor)by(rewrite Eq;exact Catalog).
assert(AnyArea:forall areaZ,Yih s(YcS areaZ) ->YdK en directory(YcS areaZ(w_ts w))).
{ intros areaZ SeedZ.
pose proof(YhbW start s mid lower bs pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor(YcS areaZ)SeedZ M Base Fresh U P Cut0 New CatS0 Gm Cm0)as WithinM.
rewrite Eq in WithinM.
destruct WithinM as(hw&ps&rs&zs&Dm&Snm&Ixm&Flm&_&_&Rdm).
pose proof(proj1 Dm)as Hw;unfold Yo in Hw,Hmid;rewrite Hmid in Hw;injection Hw as<-.
pose proof Snm as(os&fs&Bo&Tf&Gs&Sp).
destruct(Ixm hm os fs Hmid Bo Tf Gs)as(ix&IxName&IxW&IxLow&IxReady&IxApart&_&_).
set(R:=Yj1p mid hm directory ps rs zs ix(w_ts w)).
assert(KeptR:YZJ(YPQ X R)(memory b)b w bo arr).
{ exact(Yj1s X mid hm directory ps rs zs ix pl rows n floor(BuilderKeyBuffer keybuf)w bo arr idx os fs W Hmid Dm Bo Tf Gs Sp Flm ltac:(lia)IxReady IxLow IxApart Kept0). }
assert(XF:YiwR start(YPQ X R)).
{ apply(YiwX input ctxt s0 k world _ D Work).
intros q len[Xq|Rq];[|pose proof(Yj1q mid hm directory ps rs zs ix(w_ts w)floor arr q len Dm Flm ltac:(lia)IxReady IxLow ltac:(lia)Rq);lia].
exact(XF0 q len Xq). }
pose proof(Qcmk.withdrawal_loop_complete_layout(YPQ X R)(memory b)input ctxt s0 k out bo arr idx w rows(w2n n)lower D XF Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb KeptR)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut)as(Ten&KeptJ).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Here))as Cb0.
assert(HiM:w2n hm<=w2n Yz)by(pose proof W as(hm' &_&_&_&Hmid' &_&HiW&_);unfold Yo in Hmid';rewrite Hmid in Hmid';injection Hmid' as<-;exact HiW).
destruct(YVC(While withdrawal_guard withdrawal_iteration)b en(w2n hm)None Cb0 eq_refl eq_refl eq_refl(ex_intro _ hm(conj Hmid(conj(N.le_refl _)HiM)))Loop Logic.I)as(top&Htop&Span).
destruct(evaluate_invariants _ _ _ _ Loop)as(DomL&_&ByteL&_).
assert(Same:forall q len cx,R q len ->YB q len cx ->memory en cx=memory mid cx)by(intros q len cx Rq Ca;exact(proj1(proj2 KeptJ)q len cx(or_intror Rq)Ca)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))as Mb.
assert(LoopKey:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals mid)key).
{ intros key In;pose proof checked_credit_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys key In).
apply Bool.andb_true_iff in Keys as(C&K);exact(Yar _ _ C(While withdrawal_guard withdrawal_iteration,b)Cb0 K _ _ Loop). }
{ assert(Frame:forall q len,Yen mid hm directory ps rs zs q len \/YZ ix q len ->forall cx,YB q len cx ->memory en cx=memory mid cx)by(intros q len[Pc|Sg]cx Ca;[exact(Same q len cx(or_introl Pc)Ca)|exact(Same q len cx(or_intror(or_introl Sg))Ca)]).
assert(Seed:YqI mid directory(w2n hm)ps rs zs ix)by(exists hm;exact(conj Dm(conj(YeFY _ _ _ _ _ _ _ Dm(N.le_refl _))(conj IxName IxReady)))).
destruct(YMH mid en directory _ ps rs zs ix hm top Seed Mb Hmid Htop(proj1 Span)DomL ByteL(LoopKey _(or_introl eq_refl))(LoopKey _(or_intror(or_introl eq_refl)))Frame)as(h7&De&_&_&Ne).
exists h7,ps,rs,zs;split;[exact De|].
exact(Yhb3 mid en hm h7 directory ps ps rs zs _ ix Dm Rdm(fun q len J=>Frame q len(or_introl J))IxName(LoopKey _(or_intror(or_introl eq_refl)))IxReady Ne). } }
pose proof(YhbW start s mid lower bs pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor(YcS area)SeedS M Base Fresh U P Cut0 New CatS0 Gm Cm0)as WithinM.
rewrite Eq in WithinM.
destruct WithinM as(hw&ps&rs&zs&Dm&Snm&Ixm&Flm&_&_&Rdm).
pose proof(proj1 Dm)as Hw;unfold Yo in Hw,Hmid;rewrite Hmid in Hw;injection Hw as<-.
pose proof Snm as(os&fs&Bo&Tf&Gs&Sp).
destruct(Ixm hm os fs Hmid Bo Tf Gs)as(ix&IxName&IxW&IxLow&IxReady&IxApart&_&_).
set(R:=Yj1p mid hm directory ps rs zs ix(w_ts w)).
assert(KeptR:YZJ(YPQ X R)(memory b)b w bo arr).
{ exact(Yj1s X mid hm directory ps rs zs ix pl rows n floor(BuilderKeyBuffer keybuf)w bo arr idx os fs W Hmid Dm Bo Tf Gs Sp Flm ltac:(lia)IxReady IxLow IxApart Kept0). }
assert(XF:YiwR start(YPQ X R)).
{ apply(YiwX input ctxt s0 k world _ D Work).
intros q len[Xq|Rq];[|pose proof(Yj1q mid hm directory ps rs zs ix(w_ts w)floor arr q len Dm Flm ltac:(lia)IxReady IxLow ltac:(lia)Rq);lia].
exact(XF0 q len Xq). }
pose proof(Qcmk.withdrawal_loop_complete_layout(YPQ X R)(memory b)input ctxt s0 k out bo arr idx w rows(w2n n)lower D XF Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb KeptR)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut)as(Ten&KeptJ).
pose proof(Yj1m X(YPQ X R)(memory b)en w bo arr(fun q len J=>or_introl J)KeptJ)as Kept.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Here))as Cb0.
assert(HiM:w2n hm<=w2n Yz)by(pose proof W as(hm' &_&_&_&Hmid' &_&HiW&_);unfold Yo in Hmid';rewrite Hmid in Hmid';injection Hmid' as<-;exact HiW).
destruct(YVC(While withdrawal_guard withdrawal_iteration)b en(w2n hm)None Cb0 eq_refl eq_refl eq_refl(ex_intro _ hm(conj Hmid(conj(N.le_refl _)HiM)))Loop Logic.I)as(top&Htop&Span).
destruct(evaluate_invariants _ _ _ _ Loop)as(DomL&_&ByteL&_).
assert(WorldL:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ exact(Yar _ _(proj1 decoder_keeps_ws)(While withdrawal_guard withdrawal_iteration,b)Cb0 credit_loop_keeps_world _ _ Loop). }
assert(LinkM:YiwZ b w).
{ apply(Ynp mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yiwj s mid bs base hm ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hmid Heaps Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Ynp u s bs eq_refl LinkU). }
pose proof(Q0Q.withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut)as(_&LinkE).
assert(CacheE:YdW start en(w_bs w)arr)by exact(YiwQ start b en bo arr idx w pl rows n(BuilderKeyBuffer keybuf)hm top world item six index
Ten WBase Split Cb Kept Htop(proj1 Span)DomL ByteL WorldL).
assert(Same:forall q len cx,R q len ->YB q len cx ->memory en cx=memory mid cx)by(intros q len cx Rq Ca;exact(proj1(proj2 KeptJ)q len cx(or_intror Rq)Ca)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Here))as Mb.
assert(LoopKey:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals mid)key).
{ intros key In;pose proof checked_credit_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys key In).
apply Bool.andb_true_iff in Keys as(C&K);exact(Yar _ _ C(While withdrawal_guard withdrawal_iteration,b)Cb0 K _ _ Loop). }
assert(WcM:YbX mid hm world item)by exact(proj1(proj2(proj2 Cm))).
assert(HmAl:aligned 3 hm/\w2n hm<=w2n Yz).
{ pose proof W as(h8&_&_&_&Hm8&Al8&Hi8&_);unfold Yo in Hm8,Hmid;rewrite Hmid in Hm8;injection Hm8 as<-;exact(conj Al8 Hi8). }
assert(LiveE:YaC en world item).
{ pose proof Wen as(h8&_&_&_&He8&Al8&Hi8&_);unfold Yo in He8,Htop;rewrite Htop in He8;injection He8 as<-.
exists top;split;[exact Htop|split;[exact Al8|split;[exact Hi8|split;[exact WBase|]]]].
refine(Yiz mid en hm top world item WcM(proj1 Span)WorldL DomL ByteL _).
intros q len cx[(-> & ->)|Sg]Ca.
- apply(proj1(proj2 Kept)world(w2n(w_bs w)-w2n world));[left;split;reflexivity|].
destruct Cm as(_&_& (_& (_&Sl) &_&Rm&_) & (lo&hi&_&tab&_&_&_&_&Eqt&Edge&_) &_).
unfold Yj in Sl;rewrite Eqt in Sl;injection Sl as ->;unfold YB in*;lia.
- apply(proj1(proj2 Kept)q len);[right;right;left;exact Sg|exact Ca]. }
assert(ReadE:YdK en directory(YcS area(w_ts w))).
{ assert(Frame:forall q len,Yen mid hm directory ps rs zs q len \/YZ ix q len ->forall cx,YB q len cx ->memory en cx=memory mid cx)by(intros q len[Pc|Sg]cx Ca;[exact(Same q len cx(or_introl Pc)Ca)|exact(Same q len cx(or_intror(or_introl Sg))Ca)]).
assert(Seed:YqI mid directory(w2n hm)ps rs zs ix)by(exists hm;exact(conj Dm(conj(YeFY _ _ _ _ _ _ _ Dm(N.le_refl _))(conj IxName IxReady)))).
destruct(YMH mid en directory _ ps rs zs ix hm top Seed Mb Hmid Htop(proj1 Span)DomL ByteL(LoopKey _(or_introl eq_refl))(LoopKey _(or_intror(or_introl eq_refl)))Frame)as(h7&De&_&_&Ne).
exists h7,ps,rs,zs;split;[exact De|].
exact(Yhb3 mid en hm h7 directory ps ps rs zs _ ix Dm Rdm(fun q len J=>Frame q len(or_introl J))IxName(LoopKey _(or_intror(or_introl eq_refl)))IxReady Ne). }
assert(FieldsE:Yb1 en(w_ts w)).
{ destruct(YeYN start s mid M Base Fresh New)as(tx1&Ts1&Fl1).
assert(tx1=w_ts w)by(rewrite T in Ts1;injection Ts1 as<-;exact Ts).
subst tx1;refine(YhK mid en(w_ts w)Fl1 _).
intros spec In;pose proof(YCz spec In)as Off72;unfold Yj;apply(Same(w_ts w)72);[right;right;split;reflexivity|].
destruct KeptR as(_&_&h6&_&_&_&_&Fit6&_).
destruct(Fit6(w_ts w)72 ltac:(right;right;right;split;reflexivity))as(_&_&R72).
unfold YB;rewrite Yq by(pose proof(w2n_lt h6);lia);lia. }
assert(Ready:Yiwt en arr w pl rows n bo keybuf cell nibu directory floor).
{ split;[|split;[|split;[exact FieldsE|]]].
- apply(history_scan_region en _ _ _ _ _ _ _ _ _ _ _ _ _ Cen).
refine(Yj1V en directory _ _ _ ReadE).
intros q len(_&Ar);exact(Yj1l u en world item q len LiveU LiveE Ar).
- refine(Yj1l u en world item keybuf 64 LiveU LiveE _);exact(BufU keybuf BufName).
- intros w1 i1 L1;destruct(live_cache_unique en world item w1 i1 LiveE L1)as(<- & <-);split.
+exact(proj2(XF out _ en nibu world _ Out(Yn _ _ _ _ _ _ Site MergeSite)Nib0(or_introl(or_introl(conj eq_refl eq_refl))))).
+exact(proj1(proj2(proj2(proj2(proj2 Cm))))). }
assert(DomE:memaddrs en=memaddrs u)by exact(eq_trans DomL Dom).
assert(ByteE:be en=be u)by exact(eq_trans ByteL Byte).
assert(KeysE:forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals en)key=FLOOKUP(globals u)key).
{ intros key In.
pose proof entry_loop_keys as K1;rewrite List.forallb_forall in K1;specialize(K1 key In);apply Bool.andb_true_iff in K1 as(C1&K1).
pose proof entry_fresh_keys as K2;rewrite List.forallb_forall in K2;specialize(K2 key In);apply Bool.andb_true_iff in K2 as(C2&K2).
refine(eq_trans(Yar _ _ C1(While withdrawal_guard withdrawal_iteration,b)Cb0 K1 _ _ Loop)_).
exact(Yar _ _ C2(Qc2.fresh_tx_call,s)(YP _ _(proj1 M)_ _ Fresh)K2 _ mid New). }
assert(BlockE:forall a0,w2n bs<=w2n a0 ->w2n a0+8<=w2n bs+80 ->memory en a0=memory u a0).
{ intros a0 L1 L2.
assert(CaB:YB(w_bs w)80 a0)by(unfold YB;rewrite<-Eq;lia).
refine(eq_trans(proj1(proj2 Kept)(w_bs w)80 a0(or_intror(or_introl(conj eq_refl eq_refl)))CaB)_).
assert(Room6:w2n bs+80<=w2n base)by(pose proof W as(h8&a8&d8&e8&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BsBt&TabTx&_);rewrite Eq,Ts;lia).
apply Older;lia. }
assert(KeptSix:(forall row r,List.In row block_rows ->YaR u bs row r ->YaB u(w_ts w)r ->Yiw1(YZ r)(memory u)en)).
{ intros row r Ir Rpx5 R5;rewrite<-Ts in R5.
assert(KeepM:forall q0 k0 c0,YZ r q0 k0 ->YB q0 k0 c0 ->memory mid c0=memory s c0).
{ intros q0 k0 c0 Jy Ca;pose proof(Yde s base r q0 k0 R5 Jy);pose proof(proj1 R5)as Lo5;unfold sourceBase in Lo5.
unfold YB in Ca;apply Older;lia. }
assert(R5m:YaB mid hm r)by exact(Yst s mid base hm r R5 Heaps Dom Byte KeepM).
destruct SplitM as(h6&fr6&Hh6&Six6&_&_&_&Gr6).
unfold Yo in Hh6,Hmid;rewrite Hmid in Hh6;injection Hh6 as<-.
change(Yo mid hm)in Hmid.
destruct(row_member mid(w_bs w)block_rows six row Six6 Ir)as(r6&I6&Rpx6).
assert(R6:YaB mid hm r6)by(apply(proj1 Gr6);apply in_or_app;left;apply in_or_app;left;exact I6).
assert(Small:record_offset row+8<=80)by(pose proof Yh2D as Off0;rewrite List.forallb_forall in Off0;specialize(Off0 row Ir);apply N.leb_le in Off0;exact Off0).
assert(Room7:w2n bs+80<=w2n base)by(pose proof W as(h8&a8&d8&e8&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BsBt&TabTx&_);rewrite Eq,Ts;lia).
pose proof(w2n_lt base)as Lt7.
assert(CellM:Yj mid bs(record_offset row)=Yj s bs(record_offset row)).
{ unfold Yj;apply Older;rewrite Yq by lia;lia. }
assert(Same5:r6=r).
{ refine(Ya8 mid hm hm r6 r(YaQ _ _ _ R6)(YaQ _ _ _ R5m)_).
pose proof(proj2(proj1 Rpx5))as V5;pose proof(proj2(proj1 Rpx6))as V6;rewrite<-Eq in V6.
change(Yj s bs(record_offset row)=Word(Yx r))in V5.
rewrite CellM,V5 in V6;injection V6 as V6;exact(eq_sym V6). }
subst r6;intros q0 k0 c0 Jy Ca.
refine(eq_trans(proj1(proj2 Kept)q0 k0 c0 _ Ca)(KeepM q0 k0 c0 Jy Ca)).
right;right;right;exists r;exact(conj I6 Jy). }
assert(KeptAny:forall Z:word 64->N->Prop,(forall b0 k0,Z b0 k0 ->w2n bs+80<=w2n b0/\24<=k0/\w2n b0+k0<=w2n(w_ts w) /\YV(w_log w)YJ b0 k0) ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u(w_ts w)r ->Yaw Z r) ->Yiw1 Z(memory u)en/\
forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw Z r).
{ intros Z FitZ AwayRows.
pose proof W as(h8&a8&d8&e8&Hm8&_&_&_&_&_&_&_&_&_&LogOut&OutArr&_&_&BsBt&TabTx&LrTx&LwRd&LsWr&EndS&_&Slot8&_&_&_&_&_&Gr8).
unfold Yo in Hm8,Hmid;rewrite Hmid in Hm8;injection Hm8 as<-.
change(Yo mid hm)in Hmid.
assert(Room5:w2n bs+80<=w2n base)by(rewrite Eq,Ts;lia).
assert(OldZ:forall q k0 c,Z q k0 ->YB q k0 c ->memory mid c=memory s c).
{ intros q k0 c Jz Ca;destruct(FitZ q k0 Jz)as(L1&_&L3&_);unfold YB in Ca;apply Older;rewrite ?Ts;lia. }
assert(KeptZ:YZJ Z(memory b)b w bo arr).
{ split;[intros q k0 Jz;exact(proj2(proj2(proj2(FitZ q k0 Jz))))|split;[intros;reflexivity|]].
exists hm,a8,d8,e8;split;[exact Hmid|split;[intros q k0 Jz;destruct(FitZ q k0 Jz)as(L1&L2&L3&_);lia|split;[|exact(proj2 Gr8)]]].
intros q Q;destruct(proj1 Gr8 q Q)as(Rq&Aq);split;[exact Rq|].
intros c l c1 l1[O1|Jz]Sq;[exact(Aq c l c1 l1 O1 Sq)|].
destruct(FitZ c l Jz)as(L1&L2&L3&_).
destruct Q as[<-|Q].
2:{ pose proof(Yde mid hm q c1 l1 Rq Sq)as(Lq&_).
destruct Q as[<-|[<-|[]]];cbn[Yx Ymt]in Lq;left;lia. }
destruct InputIndex as(h5&log5&bk5&items5&ix5&P5&_&_&_&_&_&Rows5&Group5&_).
unfold Yo in P5,H;rewrite H in P5;injection P5 as<-.
change(Yo s base)in H.
destruct(List.Forall2_app_inv_l _ _ Rows5)as(six5&one5&_&Last5& ->).
assert(One5:exists r5,List.In r5 one5/\YaR s bs YaF r5)by(inversion Last5;eexists;split;[left;reflexivity|assumption]).
destruct One5 as(r5&In5&Rpx5).
assert(R5:YaB s base r5)by(apply(proj1 Group5);apply in_or_app;right;exact In5).
assert(R6:YaB mid hm r5).
{ refine(Yst s mid base hm r5 R5 Heaps Dom Byte _).
intros q0 k0 c0 Jy Ca;pose proof(Yde s base r5 q0 k0 R5 Jy);pose proof(proj1 R5)as Lo5;unfold sourceBase in Lo5.
unfold YB in Ca;apply Older;lia. }
assert(Cell5:Yj s bs 72=Word(Yx r5))by exact(proj2(proj1 Rpx5)).
assert(Same5:Ymt(w_bt w)a8=r5).
{ refine(Ya8 mid hm hm _ r5(YaQ _ _ _ Rq)(YaQ _ _ _ R6)_).
cbn[Yx Ymt].
assert(Eq5:Yj mid bs 72=Yj s bs 72)by(unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia).
pose proof(proj2 Slot8)as C8;change(Yj mid(w_bs w)72=Word(w_bt w))in C8.
rewrite<-Eq,Eq5,Cell5 in C8;injection C8 as C8;exact(eq_sym C8). }
rewrite Same5 in Sq.
refine(AwayRows YaF r5 ltac:(apply in_or_app;right;left;reflexivity)Rpx5 _ c l c1 l1 Jz Sq);rewrite<-Ts;exact R5. }
assert(ZF:YiwR start Z).
{ apply(YiwX input ctxt s0 k world _ D Work).
intros q k0 Jz;destruct(FitZ q k0 Jz);pose proof WorldBs as Wb9;rewrite<-?Eq in Wb9;lia. }
pose proof(Qcmk.withdrawal_loop_complete_layout Z(memory b)input ctxt s0 k out bo arr idx w rows(w2n n)lower D ZF Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb KeptZ)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut)as(_&KeptE).
split;[intros q k0 c Jz Ca;exact(eq_trans(proj1(proj2 KeptE)q k0 c Jz Ca)(OldZ q k0 c Jz Ca))|].
intros h1 old1 Hh1 Rows1 Ready1 r1 In1.
pose proof KeptE as(_&_&h9&a9&d9&e9&Hh9&_&Gr9&_).
unfold Yo in Hh1,Hh9;rewrite Hh9 in Hh1;injection Hh1 as<-.
change(Yo en h9)in Hh9.
destruct(List.Forall2_app_inv_l _ _ Rows1)as(six1&one1&Six1&Last1& ->).
apply in_app_or in In1 as[In1|In1].
2:{ assert(One1:one1=[Ymt(w_bt w)a9]).
{ refine(YuK en h9 h9(w_bs w)[YaF]_ _ _ _ _ _).
- rewrite<-Eq;exact Last1.
- constructor;[split;[|split;reflexivity]|constructor].
pose proof Wen as(h7&a7&d7&e7&Wx);decompose[and]Wx;assumption.
- intros z1 Z1;apply Ready1,in_or_app;right;exact Z1.
- intros z1[<-|[]];exact(proj1(Gr9 _(or_introl eq_refl))). }
rewrite One1 in In1;destruct In1 as[<-|[]].
intros c l c1 l1 Jz Sq;exact(proj2(Gr9 _(or_introl eq_refl))c l c1 l1(or_intror Jz)Sq). }
destruct(Yiwv en bs block_rows six1 r1 Six1 In1)as(row&Ir&Rpx1).
destruct SplitM as(h6&fr6&Hh6&Six6&_&_&_&Gr6).
unfold Yo in Hh6,Hmid;rewrite Hmid in Hh6;injection Hh6 as<-.
change(Yo mid hm)in Hmid.
destruct(row_member mid(w_bs w)block_rows six row Six6 Ir)as(r6&I6&Rpx6).
assert(R6:YaB mid hm r6)by(apply(proj1 Gr6);apply in_or_app;left;apply in_or_app;left;exact I6).
assert(R9:YaB en h9 r6).
{ unfold Yo in Hh9,Htop;rewrite Htop in Hh9;injection Hh9 as<-.
refine(Yst mid en hm top r6 R6(proj1 Span)DomL ByteL _).
intros q0 k0 c0 Jy Ca;refine(proj1(proj2 Kept)q0 k0 c0 _ Ca).
right;right;right;exists r6;exact(conj I6 Jy). }
assert(Small:record_offset row+8<=80)by(pose proof Yh2D as Off0;rewrite List.forallb_forall in Off0;specialize(Off0 row Ir);apply N.leb_le in Off0;exact Off0).
assert(Room7:w2n bs+80<=w2n base)by(rewrite Eq,Ts;lia).
pose proof(w2n_lt base)as Lt7.
assert(CellE:Yj en bs(record_offset row)=Yj s bs(record_offset row)).
{ unfold Yj;apply BlockE;rewrite Yq by lia;lia. }
assert(CellM:Yj mid bs(record_offset row)=Yj s bs(record_offset row)).
{ unfold Yj;apply Older;rewrite Yq by lia;lia. }
assert(Same1:r1=r6).
{ refine(Ya8 en h9 h9 r1 r6(YaQ _ _ _(Ready1 r1 ltac:(apply in_or_app;left;exact In1)))(YaQ _ _ _ R9)_).
pose proof(proj2(proj1 Rpx1))as V1;pose proof(proj2(proj1 Rpx6))as V6;rewrite<-Eq in V6.
rewrite CellE in V1;rewrite CellM,V1 in V6;injection V6 as V6;exact V6. }
destruct InputIndex as(h5&log5&bk5&items5&ix5&P5&_&_&_&_&_&Rows5&Group5&_).
unfold Yo in P5,H;rewrite H in P5;injection P5 as<-.
change(Yo s base)in H.
destruct(row_member s bs(block_rows++[YaF])items5 row Rows5 ltac:(apply in_or_app;left;exact Ir))as(r5&In5&Rpx5).
pose proof(proj1(proj1 Group5 r5 In5))as R5.
assert(R5m:YaB mid hm r5).
{ refine(Yst s mid base hm r5 R5 Heaps Dom Byte _).
intros q0 k0 c0 Jy Ca;pose proof(Yde s base r5 q0 k0 R5 Jy);pose proof(proj1 R5)as Lo5;unfold sourceBase in Lo5.
unfold YB in Ca;apply Older;lia. }
assert(Same5:r6=r5).
{ refine(Ya8 mid hm hm r6 r5(YaQ _ _ _ R6)(YaQ _ _ _ R5m)_).
pose proof(proj2(proj1 Rpx5))as V5;pose proof(proj2(proj1 Rpx6))as V6;rewrite<-Eq in V6.
rewrite CellM,V5 in V6;injection V6 as V6;exact(eq_sym V6). }
rewrite Same1,Same5;refine(AwayRows row r5 ltac:(apply in_or_app;left;exact Ir)Rpx5 _);rewrite<-Ts;exact R5. }
assert(Extra:(forall area0,Yih u(YcS area0) ->Yn6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor(YcS area0(w_ts w))) /\
w_buf w=YE(w_bs w) /\Yo u(w_ts w) /\aligned 3(w_ts w) /\memaddrs en=memaddrs u/\be en=be u/\
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals en)key=FLOOKUP(globals u)key) /\
(forall a0,w2n bs<=w2n a0 ->w2n a0+8<=w2n bs+80 ->memory en a0=memory u a0) /\
(forall row r,List.In row block_rows ->YaR u bs row r ->YaB u(w_ts w)r ->Yiw1(YZ r)(memory u)en) /\
forall Z:word 64->N->Prop,(forall b0 k0,Z b0 k0 ->w2n bs+80<=w2n b0/\24<=k0/\w2n b0+k0<=w2n(w_ts w) /\YV(w_log w)YJ b0 k0) ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u(w_ts w)r ->Yaw Z r) ->Yiw1 Z(memory u)en/\
forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw Z r).
{ split;[|split;[exact Key|split;[rewrite<-Ts;exact H|split;[destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call M Base eq_refl Fresh)as(h9&Hs9&_&_&Al9);unfold Yo in H;rewrite H in Hs9;injection Hs9 as E9;rewrite<-Ts,E9;exact Al9|split;[exact DomE|split;[exact ByteE|split;[exact KeysE|split;[exact BlockE|split;[exact KeptSix|exact KeptAny]]]]]]]]].
intros area0 Seed0;apply(history_scan_region en _ _ _ _ _ _ _ _ _ _ _ _ _ Cen).
exact(AnyArea area0(Yj1o u s(YcS area0)eq_refl Seed0)). }
exists en,fin,idx,w,keybuf,pins,directory,floor;split;[exact CallerMerge|split;[exact Merge|split;[exact(YjL _ _ _ _ Done)|split;[exact TimeFin|split;[exact(eq_sym Eq)|]]]]].
split;[|split;[exact Ready|split;[exact BufName|split;[intros w1 i1 L1;destruct(live_cache_unique en world item w1 i1 LiveE L1)as(<- & <-);exact LiveU|exact Extra]]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _(conj _(conj CacheE LinkE))))))))));lia.
Qed.
End Qcoa.
Module Qcob.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE.
Import QXK QdR.
Import QA7 Qf6 QbA Qa3 Qaq QZ Qcm Qbs Qa9 QcK Qbd QwT Qad Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QaV QX8 QZq QY9 Qxz QLz Q0T QTq QXn Qjg Qii QvJ Qah Qa7 QT7 QE2 QHq Q0D QXQ QkB QDK QU3 QWo QaB Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qax Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD Qdc Qdy QfV Qh3 Qkn QfX Qco Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Qq7 QaP.
Import Q1Q Q2p Q25 Q1k Qez QG8 Qhz Qep QcoW Qb6o QK0 Qkm Qpr QchE QQe QBG Qyc QrI QPp Q1l QbP QapK QcoX Qb6t.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Definition Yj30 {F}(Y:word 64->N->Prop)(s:state 64 F)bs pl rows n bo arr tx log buf(X:word 64->N->Prop):=
(forall b k,Y b k ->X b k) /\
Yj2m s bs tx(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)X/\
X buf 64/\X(n2w 88)(w2n arr+128-88).
Definition Yj31 {F}(Y:word 64->N->Prop)out(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,YcM s hp directory segments records zones/\
YlB s hp bs pl rows n bo arr tx log builder segments records zones/\
YqP s bs pl rows n bo arr tx log builder buf segments records zones/\
Ywb directory records zones floor/\floor<=w2n hp/\
YRK segments records zones bs tx buf cell/\
exists X,Yj30 Y s bs pl rows n bo arr tx log buf X/\
YCw X s directory out hp segments records zones.
Lemma Yj32 {F}Y(s t:state 64 F)bs pl rows n bo arr tx log buf X:Yl t=Yl s ->Yj30 Y s bs pl rows n bo arr tx log buf X ->Yj30 Y t bs pl rows n bo arr tx log buf X.
Proof. intros E R;change(Yj30 Y(Yl t)bs pl rows n bo arr tx log buf X);rewrite E;exact R. Qed.
Lemma Yj33 {F}Y out(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yl t=Yl s ->Yj31 Y out s bs pl rows n bo arr tx log buf cell directory floor ->Yj31 Y out t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros E(hp&parts&records&zones&A&B&C&D0&E0&F0&X&R&O).
exists hp,parts,records,zones.
split;[exact(Yuc s t hp directory parts records zones E A)|].
split;[change(YlB(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones);rewrite E;exact B|].
split;[exact(YeDo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones E C)|].
split;[exact D0|split;[exact E0|split;[exact F0|]]].
exists X;exact(conj(Yj32 Y s t _ _ _ _ _ _ _ _ _ X E R)(Yezb X s t hp directory out parts records zones E O)).
Qed.
 
Theorem Yj34 {F}(Y:word 64->N->Prop)out(s t:state 64 F)hp top dir parts more records zones bs pl rows n bo arr tx log buf X:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->YcM s hp dir parts records zones ->YlB s hp bs pl rows n bo arr tx log builder parts records zones ->YqP s bs pl rows n bo arr tx log builder buf parts records zones ->Yj30 Y s bs pl rows n bo arr tx log buf X ->YCw X s dir out hp parts records zones ->YcM t top dir more records zones ->YlB t top bs pl rows n bo arr tx log builder more records zones ->Ya1 t bs pl rows n bo arr tx log builder ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall X0:word 64->N->Prop,(forall b k,X0 b k ->w2n arr+128<=w2n b) ->YsW X0(memory s)s bs pl rows n bo arr tx log buf ->YsW X0(memory s)t bs pl rows n bo arr tx log buf) ->exists X1,Yj30 Y t bs pl rows n bo arr tx log buf X1/\YCw X1 t dir out top more records zones.
Proof.
intros builder Low Dir Snap Ix(In&Held&Buf&Front)(origin&registry&R&Group&Acc&Private)DirT SnapT Act Grow Dom Byte Step.
destruct(Yj2p X origin s hp dir registry R out bs pl rows n bo arr tx log buf parts records zones Group Acc(proj1 Dir)Held Buf Front Low Snap Ix)as(Beside&High).
pose proof(Step _ High Beside)as After.
pose proof Act as(h&_&_&Hh&Al&Limit&_).
pose proof(proj1 DirT)as Top;unfold Yo in Hh,Top;rewrite Top in Hh;injection Hh as<-.
exists(Yj2n t bs tx(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)X).
split.
- split;[intros b k I;left;exact(In b k I)|split;[apply Yj2o|split;left;assumption]].
- exact(Yj2q X origin s t hp top dir registry R out bs pl rows n bo arr tx log buf more records zones Group Acc Private(proj1 DirT)Al(conj Grow Limit)Dom Byte(eq_trans(proj1(proj2 DirT))(eq_sym(proj1(proj2 Dir))))SnapT After).
Qed.
End Qcob.
Module Qcoc.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE.
Import QXK QdR.
Import QA7 Qf6 QbA Qa3 Qaq QZ Qcm Qbs Qa9 QcK Qbd QwT Qad Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QaV QX8 QZq QY9 Qxz QLz Q0T QTq QXn Qjg Qii QvJ Qah Qa7 QT7 QE2 QHq Q0D QXQ QkB QDK QU3 QWo QaB Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qax Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD Qdc Qdy QfV Qh3 Qkn QfX Qco Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Qq7 QaP.
Import Q1Q Q2p Q25 Q1k Qez QG8 Qhz Qep Qb6o QK0 Qkm Qpr QchE QQe QBG Qyc QrI QbP QapK QcoX Qb6t Qcob QcoW QUC QFR QQH Q1l QPp QYy QrD Qls QdW QMJ.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Theorem Yj35 {F}(X:word 64->N->Prop)m0(s:state 64 F)hp bs pl rows n bo arr tx log buf old fresh:Yo s hp ->Yiw1 X m0 s ->
(forall b k,X b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) ->
(forall b k,X b k ->YV b k buf 64) ->40<=w2n bs+80-88 ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Yaw X r) ->YEh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ->
(forall r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->YaB s hp r ->Yaw X r) ->YsW X m0 s bs pl rows n bo arr tx log buf.
Proof.
intros H Words Fits Buf Wide B T G Rows Ix IxApart.
set(owns:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:owns(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;auto 12).
split;[exact Words|split;[exact Buf|split]].
- intros h xs ys Hh Bx Ty Gx.
destruct(Ix h xs ys Hh Bx Ty Gx)as(r&N1&W1&L1&R1&A1&A2).
exists r;do 6(split;[assumption|]).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as<-.
refine(Yiw4 X r(fun b len=>b=n2w 88/\len=40)40 ltac:(lia)(conj eq_refl eq_refl)_(IxApart r N1 R1)).
intros b len c q(-> & ->)Seg;left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Yde s hp r c q R1 Seg));lia.
- exists hp;split;[exact H|split;[exact Fits|]].
exists old,fresh;split;[exact B|split;[exact T|split;[exact G|]]].
intros r I;exact(Yiw4 X r owns(w2n bs+80-88)Wide Own(proj2(proj1 G r I))(Rows r I)).
Qed.
 
Theorem Yj36 {F}(X:word 64->N->Prop)m0(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:YKT X s bs pl rows n bo arr tx log buf cell directory floor ->YsW X m0 s bs pl rows n bo arr tx log buf ->YdK s directory(Ypp X).
Proof.
intros(hp&ps&rs&zs&Dir&_&_&_&_&_&Guard) (_&_&Index&h1&H1&_& (os&fs&Bo&Tx&Gr&_)).
pose proof Dir as(Hp&Nm&Low&Bound&Bix&Lists).
unfold Yo in H1,Hp;rewrite Hp in H1;injection H1 as<-.
exists hp,ps,rs,zs;split;[exact Dir|split;[|split]].
- intros b len Piece c k In;destruct(Guard c k In)as(Cov&Rows&Zones).
exact(YCc s hp directory ps rs zs c k Lists Cov Rows Zones b len Piece).
- intros q Nq Rq b len Seg c k In.
destruct(Index hp os fs Hp Bo Tx Gr)as(r&Nr&_&_&Rr&_&_&Sep).
assert(E:q=r).
{ refine(Ya8 s hp hp q r(YaQ _ _ _ Rq)(YaQ _ _ _ Rr)_);rewrite Nr in Nq;injection Nq;auto. }
subst q;pose proof(YRu X r Sep c k b len In Seg);unfold YiP,YV in*;tauto.
- intros ad Rec k;refine(YD6 s(zs ad k)_ ad _ _ _(catalog_lists _ _ _ _ _ Lists ad Rec k)).
intros b len Z c q In;destruct(Guard c q In)as(_&_&Zones);exact(Zones ad k b len Rec Z).
Qed.
 
Definition Yj37(registry:word 64->table_instance->Prop)(R:word 64->N->Prop)c k:=R c k \/exists p r,registry p r/\YZ r c k.
 
Theorem Yj38(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell directory floor hp registry R(Z:word 64->N->Prop):Yo s hp ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
(forall b k,Yj37 registry R b k \/Z b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp) ->YdK s directory(Ypp(Yj37 registry R)) ->YdK s directory(Ypp Z) ->YKT(fun b k=>Yj37 registry R b k \/Z b k)s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros H Cat Fits ReadR ReadZ.
pose proof Cat as(h&ps&rs&zs&Dir&_).
assert(Both:YdK s directory(Ypp(fun b k=>Yj37 registry R b k \/Z b k))).
{ refine(YBt s h directory ps rs zs _ Dir _).
intros p k[J|J];[refine(Yj1V s directory _ _ _ ReadR)|refine(Yj1V s directory _ _ _ ReadZ)];intros b l A;exact(A p k J). }
refine(Yiws _ _ s _ _ _ _ _ _ _ _ _ _ _ _ hp H Fits _(history_scan_region s _ _ _ _ _ _ _ _ _ _ _ _ _ Cat Both)).
intros b k J;right;intros p l A;pose proof(A b k J);unfold YiP,YV in*;tauto.
Qed.
Lemma Yj39 registry R(Z:word 64->N->Prop)parts records zones:
(forall b k,Yj37 registry R b k \/Z b k ->Ycx parts records zones b k) ->Yk7 registry R records zones.
Proof.
intros Guard c k J;destruct(Guard c k(or_introl J))as(_&A&B);split;[exact A|].
intros b len(ad&kind&Rec&Zone);exact(B ad kind b len Rec Zone).
Qed.
 
End Qcoc.
Module Qcod.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE.
Import QXK QdR.
Import QA7 Qf6 QbA Qa3 Qaq QZ Qcm Qbs Qa9 QcK Qbd QwT Qad Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QaV QX8 QZq QY9 Qxz QLz Q0T QTq QXn Qjg Qii QvJ Qah Qa7 QT7 QE2 QHq Q0D QXQ QkB QDK QU3 QWo QaB Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qax Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD Qdc Qdy QfV Qh3 Qkn QfX Qco Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Qq7 QaP.
Import Q1Q Q2p Q25 Q1k Qez QG8 Qhz Qep Qb6o QK0 Qkm Qpr QchE QQe QBG Qyc QrI QbP QapK QcoX Qb6t Qcob QUC QFR QQH Q1l QYy QrD Qls QdW QMJ Qcoc Q3c QcoW QPp QI9 QeQ QiN QXC QW3 QWX QpA QOG QC8.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
 
Definition Yj3A(R:word 64->N->Prop)(packet b:word 64)(n:N):=(R b n/\n<>96) \/(b=packet/\n=96).
Lemma Yj3B R packet b n:R packet 96 ->Yj3A R packet b n ->R b n.
Proof. intros P[(H&_)|(-> & ->)];assumption. Qed.
Lemma Yj3C {F}(s t:state 64 F)hp stop rows(R R1:word 64->N->Prop):YeKB s hp rows R ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n,R1 b n ->R b n) ->(forall l,R l 24 ->R1 l 24) ->
(forall rec r,rows rec r ->forall b n a,YZ r b n \/(b=rec/\n=24) ->YB b n a ->memory t a=memory s a) ->YeKB t stop rows R1.
Proof.
intros(Rows&Pairs)Le Dom Be Less More Same;split;[|exact Pairs].
intros rec r H;destruct(Rows rec r H)as(G&Ma& (B32&Row&Ap&Ow) &Out&B1&B2).
assert(Seg:forall c k a,YZ r c k ->YB c k a ->memory t a=memory s a)by(intros c k a Sg Ca;exact(Same rec r H c k a(or_introl Sg)Ca)).
split;[rewrite(Same rec r H rec 24 rec);[exact G|right;split;reflexivity|unfold YB;lia]|].
split;[rewrite Dom;exact Ma|split;[|split;[intros b n J;exact(Out b n(Less b n J))|lia]]].
split;[exact B32|split;[exact(YqT t hp stop r(Yeq s t hp r Row Dom Be Seg)Le)|split;[intros b n c k J;exact(Ap b n c k(Less b n J))|]]].
exact(YeJj t _ _ _ _ More(YWV s t hp r _ _ Row Dom Seg Ow)).
Qed.
Lemma Yj3D {F}(s t:state 64 F)hp stop R out:Y6A s hp R out ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall l a,R l 24 ->YB l 24 a ->memory t a=memory s a) ->Y6A t stop(Yj3A R out)out.
Proof.
intros(Below&Data&Disj&Formed&Ro&_&_&_)Ht At Bound Keep.
pose proof(Yj3B R out)as Less.
pose proof(w2n_lt Yz)as HL;change(dimword 64)with 18446744073709551616 in HL.
split;[intros b len H;destruct(Below b len(Less b len Ro H));lia|split].
{ intros l d u c[(Rl&_)|(_&Bad)] (V&Rest);[|discriminate Bad].
destruct(Below l 24 Rl)as(_&_&L3);assert(B3:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
left;split;[|lia].
refine(Data l d u c Rl(conj(YeJU s t l d u c B3 _ V)Rest)).
intros off In;exact(Keep l _ Rl(YeJc l off In B3)). }
split;[intros b n c k J K;exact(Disj b n c k(Less b n Ro J)(Less c k Ro K))|split;[|split;[right;split;reflexivity|split;[exact Ht|split;[exact At|lia]]]]].
intros l[(Rl&_)|(_&Bad)];[|discriminate Bad];destruct(Formed l Rl)as(d&u&c&Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_&_&L3);assert(Room:w2n l+24<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(YeJb s t out l d u c Room _ Sl).
intros off In;exact(Keep l _ Rl(YeJc l off In Room)).
Qed.
 
Theorem Yj3E {F} (X Y:word 64->N->Prop)(origin s t:state 64 F)hp top dir registry R out more records zones:Ye7 X origin s hp registry R out ->Yjp s hp dir registry R X ->Yk7 registry R records zones ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->Yb9(YnV s hp dir registry R X)s t ->
(forall b n,Y b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top/\
(X b n \/forall c k,Yyg s hp dir registry R X out c k ->YV b n c k)) ->YCw Y t dir out top more records zones.
Proof.
intros Group(Name&Low&A)Private P Al Bound Dom Byte Same Keep Fresh.
destruct(YJ6 _ _ _ _ _ A)as(ks&ns&ord&half&AT).
pose proof Group as((G&Xs&_) &Reg).
pose proof Reg as(_&_&_&_&Ro&_).
set(R1:=Yj3A R out).
assert(Less:forall b n,R1 b n ->R b n)by(intros b n J;exact(Yj3B R out b n Ro J)).
assert(InR:forall b n,R1 b n ->Yyg s hp dir registry R X out b n)by(intros b n[J|J];[left;left;left;exact J|right;exact J]).
assert(InRow:forall rec r,registry rec r ->forall b n,YZ r b n \/(b=rec/\n=24) ->YnV s hp dir registry R X b n)by(intros rec r I b n J;left;right;exists rec,r;split;[exact I|tauto]).
exists t,registry,R1;split;[split|split].
- split;[|split;[|intros b n a _ _;reflexivity]].
+refine(Yj3C s t hp top registry R R1 G(proj1 Bound)Dom Byte Less _ _);[intros l Rl;left;split;[exact Rl|discriminate]|].
intros rec r I b n a J Ca;exact(Keep b n a(InRow rec r I b n J)Ca).
+intros b n Own;destruct(Fresh b n Own)as(B&N0&E&Away);do 3(split;[assumption|]).
destruct Away as[Old|Away].
*destruct(Xs b n Old)as(_&_&_&Aw&Rw);split;[intros c k I;exact(Aw c k(Less c k I))|exact Rw].
*split;[intros c k I;exact(Away c k(InR c k I))|].
intros rec r I;split;[intros c k Seg;exact(Away c k(or_introl(InRow rec r I c k(or_introl Seg))))|exact(Away rec 24(or_introl(InRow rec r I rec 24(or_intror(conj eq_refl eq_refl)))))].
- refine(Yj3D s t hp top R out Reg P Al Bound _).
intros l a Rl Ca;refine(Keep l 24 a(or_introl(or_introl(conj Rl _)))Ca);discriminate.
- split;[rewrite Same;exact Name|split;[exact Low|]];apply(Y2G t top dir _ _ ks ns ord half).
refine(Y9e s t hp top dir _ _ _ _ ks ns ord half AT(proj1 Bound)Dom Byte _ _(fun _ V=>V)).
+intros b n a Own Cell;refine(Keep b n a(or_intror _)Cell).
exact(YV5 s hp dir _ _ ks ns ord half b n AT Own).
+apply Y8G;intros p len Own c k Seg.
pose proof(YV5 s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
destruct Own as[Held|[New|Member]].
*exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_introl(Less p len Held))).
*destruct(Fresh p len New)as(_&_&_& [Old|Away]).
{ exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_introl Old))). }
pose proof(Away c k(or_introl(or_intror Piece)))as Z;unfold YV in*;tauto.
*exact(YJm _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
- intros c k J;refine(Private c k _);destruct J as[J|J];[left;exact(Less c k J)|right;exact J].
Qed.
 
Theorem Yj3F {F}(X Z:word 64->N->Prop)m0(origin s t:state 64 F)hp top dir registry R out bs pl rows n bo arr tx log buf more records zones:let owns:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
Ye7 X origin s hp registry R out ->Yjp s hp dir registry R X ->Yk7 registry R records zones ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b k,Z b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n top/\forall c q,Yyg s hp dir registry R X out c q ->YV b k c q) ->Yb9(YnV s hp dir registry R X)s t ->YsW(Yyg s hp dir registry R X out)m0 t bs pl rows n bo arr tx log buf ->YCw(Yj2n t bs tx owns(fun b k=>X b k \/Z b k))t dir out top more records zones.
Proof.
intros owns Group Acc Private Top Al Span Dom Byte Same Fits Kept(_&_&Index&h&Hh&_&SnapX).
unfold Yo in Hh,Top;rewrite Top in Hh;injection Hh as<-.
refine(Yj3E X _ origin s t hp top dir registry R out more records zones Group Acc Private Top Al Span Dom Byte Same Kept _).
destruct SnapX as(old&fresh&B&T&G&Sep).
intros b k[[Old|New]|[(h&xs&ys&item&Hh&Bx&Ty&Gx&I&Seg)|(h&r&Hh&N1&R1&Seg)]].
- pose proof Group as((_&Xs&_) &_);destruct(Xs b k Old)as(L&W&E&_).
split;[exact L|split;[exact W|split;[lia|left;exact Old]]].
- destruct(Fits b k New)as(L&W&E&A);exact(conj L(conj W(conj E(or_intror A)))).
- unfold Yo in Hh;rewrite Top in Hh;injection Hh as<-.
destruct(Yp3 t top top bs tx _ _ old fresh xs ys _ _ B T G Bx Ty Gx)as(<- & <-).
destruct(YYx t top item b k(proj1(proj1 G item I))Seg)as(L&W&E).
split;[exact L|split;[exact W|split;[exact E|right]]].
intros c q J;pose proof(YRu _ item(Sep item I)c q b k J Seg);unfold YV in*;tauto.
- unfold Yo in Hh;rewrite Top in Hh;injection Hh as<-.
destruct(Index top old fresh Top B T G)as(q&N2&_&_&R2&_&_&SepR).
assert(r=q).
{ apply(Y6h t top top);[exact(YaQ t top r R1)|exact(YaQ t top q R2)|].
rewrite N1 in N2;injection N2 as E;exact E. }
subst q;destruct(YYx t top r b k R1 Seg)as(L&W&E).
split;[exact L|split;[exact W|split;[exact E|right]]].
intros c q J;pose proof(YRu _ r SepR c q b k J Seg);unfold YV in*;tauto.
Qed.
End Qcod.
Module Qcoe.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg QgT Qm0 Qcnj.
Import QcoS Q3c Qcnf QcoV QcoT QcoU.
Import QcoY QcoZ Qcoa Qcoc Qcod Qcob QcoX QUC QPp QQH QFR QVV.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition Yj3G(u en:S)(bs arr tx:word 64):=forall A:word 64->N->Prop,(forall b k,A b k ->w2n arr+128<=w2n b/\24<=k/\w2n b+k<=w2n tx) ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u tx r ->Yaw A r) ->Yiw1 A(memory u)en/\
forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw A r.
 
Definition Yj3H(u en:S)(bs log tx:word 64):=forall Z:word 64->N->Prop,(forall b k,Z b k ->w2n bs+80<=w2n b/\24<=k/\w2n b+k<=w2n tx/\YV log YJ b k) ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u tx r ->Yaw Z r) ->Yiw1 Z(memory u)en/\
forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw Z r.
Lemma merge_entry_above u en bs arr log tx:w2n bs+80<=w2n arr+128 ->w2n log+YJ<=w2n arr+128 ->Yj3H u en bs log tx ->Yj3G u en bs arr tx.
Proof.
intros Bs Log K A Fit Rows;refine(K A _ Rows).
intros b k J;destruct(Fit b k J)as(L&W&E);repeat split;[lia|exact W|exact E|unfold YV;left;lia].
Qed.
 
Definition Yj3I(bs arr log b:word 64)(k:N):=
(b=YE bs/\k=w2n log-w2n(YE bs)) \/
(b=(log+n2w YJ)%w/\k=w2n arr+128-(w2n log+YJ)).
Lemma Yj3J u en bs arr log tx pl rows n bo builder:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->Yj3H u en bs log tx ->Ya1 en bs pl rows n bo arr tx log builder ->
(forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u tx r ->Yaw(YCl bs arr)r) ->forall h1 old1,Yo en h1 ->List.Forall2(YaR en bs)(block_rows++[YaF])old1 ->
(forall r,List.In r old1 ->YaB en h1 r) ->forall r,List.In r old1 ->Yaw(YCl bs arr)r.
Proof.
intros L1 L2 L3 L4 L5 K Active Gap h1 old1 H1 Rows1 Ready1 r I.
pose proof(w2n_lt tx)as Lt.
assert(Pos:0<YJ)by(vm_compute;reflexivity).
assert(Off:w2n(log+n2w YJ)%w=w2n log+YJ)by(apply Yq;lia).
destruct(K(Yj3I bs arr log))as(_&Away).
- intros b k[(-> & ->)|(-> & ->)];rewrite ?Off;unfold YV;rewrite ?Off;lia.
- intros row q Ir Rep Rq b k c l J Seg.
pose proof(Gap row q Ir Rep Rq _ _ c l(conj eq_refl eq_refl)Seg)as Ap.
destruct J as[(-> & ->)|(-> & ->)];unfold YV,Yc6 in*;rewrite ?Off;lia.
- destruct Active as(hp&old&fresh&Hh&_&_&_&_&_&_&Rows&_&_&Group&_).
unfold Yo in H1,Hh;rewrite H1 in Hh;injection Hh as<-;change(Yo en h1)in H1.
assert(Eq:old1=old).
{ refine(YuK en h1 h1 bs _ old1 old Rows1 Rows Ready1 _).
intros q J;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl J)))). }
subst old.
pose proof(proj1 Group r(in_or_app _ _ _(or_introl I)))as(Rr&Own).
intros b k c l(-> & ->)Seg.
pose proof(Own log YJ c l ltac:(left;unfold Ybq,journal_output_regions;tauto)Seg)as A0.
pose proof(Away h1 old1 H1 Rows1 Ready1 r I _ _ c l(or_introl(conj eq_refl eq_refl))Seg)as A1.
pose proof(Away h1 old1 H1 Rows1 Ready1 r I _ _ c l(or_intror(conj eq_refl eq_refl))Seg)as A2.
pose proof(YYx en h1 r c l Rr Seg)as Len.
unfold YV,Yc6 in*;rewrite Off in A2;lia.
Qed.
Section Entry.
Context(u en:S)(bo arr pl rows:word 64)(n:word 64)(bs cell tx log buf:word 64)(directory:word 64)(floor:N).
Hypothesis Cat:YbR u bo arr pl rows n bs cell.
Hypothesis Ptr:Yo u tx.
Hypothesis KeyU:FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf).
Hypothesis Kept:Yj3G u en bs arr tx.
Hypothesis Dom:memaddrs en=memaddrs u.
Hypothesis Byte:be en=be u.
Hypothesis Keys:forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals en)key=FLOOKUP(globals u)key.
Hypothesis Active:Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Hypothesis Scan:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor.
Hypothesis Fields:Yb1 en tx.
Hypothesis Bs88:128<=w2n bs.
Lemma entry_heap:exists top,Yo en top/\aligned 3 top/\w2n top<=w2n Yz/\w2n tx+72<=w2n top.
Proof. destruct Active as(h&old&fresh&Hh&Al&Hi&Fit1&Fit2&_);exists h;split;[exact Hh|split;[exact Al|split;[exact Hi|lia]]]. Qed.
 
Lemma Yj3K r top:Yo en top ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)) ->YaB en top r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx r)) /\YaB u tx r.
Proof.
intros Ht N1 R1.
rewrite(Keys(Yag false)ltac:(cbn[List.In];tauto))in N1.
pose proof Cat as(_&_& (h&log1&bk&items&ix&P&_&_&_&_&_&Rows&Group&_&_&NameI&_&Low&RI&Away&_) &_).
unfold Yo in P,Ptr;rewrite Ptr in P;injection P as<-;change(Yo u tx)in Ptr.
destruct(Kept(YZ ix))as(Words&_).
- intros b k Seg;pose proof(YYx u tx ix b k RI Seg);pose proof(proj1(Yde u tx ix b k RI Seg));lia.
- intros row r0 I Rep R0 c l p k Seg Sr.
destruct(Yzr _ _ _ Rows row I)as(q&J& (_&Fq) &_).
pose proof(proj2(proj1 Rep))as F0;rewrite Fq in F0;injection F0 as F0.
assert(r0=q)by exact(Ya8 u tx tx r0 q(YaQ _ _ _ R0)(YaQ _ _ _(proj1(proj1 Group q J)))(eq_sym F0)).
subst q.
pose proof(Away p k c l(or_intror(or_intror(ex_intro _ r0(conj J Sr))))Seg);unfold YV in*;tauto.
- destruct entry_heap as(top1&Ht1&_&_&Room);unfold Yo in Ht,Ht1;rewrite Ht in Ht1;injection Ht1 as<-.
assert(Rn:YaB en top ix)by(refine(Yst u en tx top ix RI ltac:(lia)Dom Byte _);intros c l a Sg Ca;exact(Words c l a Sg Ca)).
pose proof N1 as N0;rewrite NameI in N0;injection N0 as N0.
rewrite(Ya8 en top top r ix(YaQ _ _ _ R1)(YaQ _ _ _ Rn)(eq_sym N0)).
exact(conj NameI RI).
Qed.
 
Theorem Yj3L A:Yj2t u bs arr buf tx A ->YsW A(memory u)en bs pl rows n bo arr tx log buf.
Proof.
intros(Fit&Rows&Buf&Ix).
destruct(Kept A Fit Rows)as(Words&RowsE).
destruct entry_heap as(top&Ht&_&_&Room).
pose proof Scan as(h&ps&rs&zs&Dir& (old&fresh&B&T&G&_) &Index&_).
pose proof(proj1 Dir)as P;unfold Yo in P,Ht;rewrite Ht in P;injection P as<-;change(Yo en top)in Ht.
refine(Yj35 A(memory u)en top bs pl rows n bo arr tx log buf old fresh Ht Words _ Buf ltac:(lia)B T G _ _ _).
- intros b k J;destruct(Fit b k J)as(L&W&E).
pose proof Cat as((_&_&_&_&_) &_& (h5&log5&bk5&it5&ix5&_&_&_&_&L5&_) &_);lia.
- intros r I;apply in_app_or in I as[I|I].
+refine(RowsE top old Ht B _ r I);intros q J;exact(proj1(proj1 G q(in_or_app _ _ _(or_introl J)))).
+intros b k c l J Seg;left.
destruct(Yiwv en tx tx_rows fresh r T I)as(row&Ir& (_&Cr) &_).
pose proof(Fields _ _ Ir Cr).
pose proof(proj1(Yde en top r c l(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))Seg)).
destruct(Fit b k J);lia.
- exact(YeDl en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ps rs zs Index).
- intros r N1 R1;destruct(Yj3K r top Ht N1 R1)as(N0&R0);exact(Ix r N0 R0).
Qed.
End Entry.
End Qcoe.
Module Qcof.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg QgT Qm0 Qcnj.
Import QcoS Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QQH QFR QVV Qcoe QcoZ Q3c QchM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem Yj3M(u en:S)(bo arr pl rows n bs cell tx log buf directory:word 64)(floor:N)item last hp dir origin packet registry regions records zones X z h peers st:YbR u bo arr pl rows n bs cell ->Yo u tx ->Yj3G u en bs arr tx ->memaddrs en=memaddrs u ->be en=be u ->
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals en)key=FLOOKUP(globals u)key) ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->Yb1 en tx ->128<=w2n bs ->
(forall area,Yih u(YcS area) ->Yn6 en bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)) ->Y8A u bs arr item last hp dir origin packet registry regions records zones X ->Yix1 last u hp dir bs arr buf records zones X ->Yj2t u bs arr buf tx(Yyg last hp dir registry regions X packet) ->Yj2t u bs arr buf tx(Y3F z h bs peers st) ->
(forall c l,YZ st c l ->X c l) ->
(forall c l,Y3F z h bs peers st c l ->Yih u(YcS(YiP c l))) ->
(forall c l,YnX z h bs peers c l ->forall p k,Yyg last hp dir registry regions X packet p k ->YV c l p k) ->directory=dir/\
YsW(Y3F z h bs peers st)(memory u)en bs pl rows n bo arr tx log buf/\
YKT(Y3F z h bs peers st)en bs pl rows n bo arr tx log buf cell directory floor/\
Yj31(fun b k=>X b k \/YnX z h bs peers b k)packet en bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Cat Ptr Kept Dom Byte Keys Active Scan Fields Bs88 Within Saved Facts ClearP ClearQ StX SeedQ TarP.
pose proof(Yj3L u en bo arr pl rows n bs cell tx log buf directory floor Cat Ptr Kept Dom Byte Keys Active Scan Fields Bs88)as Beside.
pose proof(Beside _ ClearP)as BeP;pose proof(Beside _ ClearQ)as BeQ.
destruct(entry_heap en bo arr pl rows n bs tx log buf Active Bs88)as(top&Ht&Al&Hi&Room).
pose proof Saved as(ws0&pl0&msg0&Group&Accounts&Private&_&X88&Bal&GrowS&DomS&ByteS&KeptS).
pose proof Facts as(parts&Buf&_).
pose proof(GrowS tx Ptr)as Le.
assert(SeedR:Yih u(YcS(YcS(Yiqm registry regions)tx)))by exact(Yj2g last u origin bs arr item hp dir packet registry regions records zones X buf tx Saved Facts Ptr).
pose proof Scan as(h0&ps0&rs0&zs0&Dir0&_).
assert(EqD:directory=dir).
{ pose proof(proj1(proj2 Dir0))as N1;rewrite(Keys(strlit "bal_accounts")ltac:(cbn[List.In];tauto)),Bal in N1;now injection N1. }
subst directory.
assert(Reads:forall area,Yih u(YcS area) ->YdK en dir(YcS area tx)).
{ intros area Sd;destruct(Within area Sd)as(h1&ps&rs&zs&D&_&_&_&_&_&R);exists h1,ps,rs,zs;exact(conj D R). }
assert(ReadR:YdK en dir(Ypp(Yj37 registry regions))).
{ refine(Yj1V en dir _ _ _(Reads _ SeedR)).
intros b k(_& (_&A))p l J;exact(A p l J). }
assert(ReadQ:YdK en dir(Ypp(Y3F z h bs peers st))).
{ refine(YBt en h0 dir ps0 rs0 zs0 _ Dir0 _).
intros p k J;refine(Yj1V en dir _ _ _(Reads _(SeedQ p k J))).
intros b l(_&A);exact A. }
assert(FitQ:forall b k,Y3F z h bs peers st b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n top)by(intros b k J;destruct(proj1 ClearQ b k J);pose proof(proj1(proj2 BeQ));destruct BeQ as(_&_&_&h2&H2&F2&_);assert(h2=top)by(unfold Yo in H2,Ht;rewrite Ht in H2;now injection H2);subst h2;exact(F2 b k J)).
assert(FitR:forall b k,Yj37 registry regions b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n top).
{ intros b k J.
assert(PR:Yu6 registry regions X b k)by(destruct J as[J|(p&r&I&Seg)];[left;exact J|right;right;exists p,r;split;[exact I|left;exact Seg]]).
destruct(YeNl X origin last hp registry regions packet Group b k PR);lia. }
pose proof(Yj38 en bs pl rows n bo arr tx log buf cell dir floor top registry regions(Y3F z h bs peers st)Ht Scan
ltac:(intros b k[J|J];[exact(FitR b k J)|exact(FitQ b k J)])ReadR ReadQ)as(h1&ps&rs&zs&D1&Sn1&Ix1&F1&B1&W1&Guard).
pose proof(proj1 D1)as P1;unfold Yo in P1,Ht;rewrite Ht in P1;injection P1 as<-;change(Yo en top)in Ht.
split;[reflexivity|split;[exact BeQ|split]].
- exists top,ps,rs,zs;do 6(split;[assumption|]);intros b k J;exact(Guard b k(or_intror J)).
- exists top,ps,rs,zs;do 6(split;[assumption|]).
exists(Yj2n en bs tx(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(fun b k=>X b k \/YnX z h bs peers b k)).
split.
+split;[intros b k J;left;exact J|split;[apply Yj2o|split;left;left;assumption]].
+refine(Yj3F X(YnX z h bs peers)(memory u)origin last en hp top dir registry regions packet bs pl rows n bo arr tx log buf ps rs zs
Group Accounts(Yj39 registry regions _ ps rs zs Guard)Ht Al ltac:(lia)(eq_trans Dom DomS)(eq_trans Byte ByteS)_ _ _ BeP).
*rewrite(Keys(strlit "bal_accounts")ltac:(cbn[List.In];tauto)),Bal;exact(eq_sym(proj1 Accounts)).
*intros b k J;destruct(FitQ b k(or_introl J))as(A1&A2&A3);exact(conj A1(conj A2(conj A3(TarP b k J)))).
*intros c l a J Ca;exact(eq_trans(proj1 BeP c l a(or_introl J)Ca)(KeptS c l a J Ca)).
Qed.
End Qcof.
Module Qcog.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q3r Q3Q Q4m QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg QgT Qm0.
Import QcoS Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QQH QFR QVV Qcoe QcoZ Q3c QchM Qcof Qtz Qcnj QBE QchK QUt QU8 Qvv Qvm QchT QBG Qpp QaI QMJ Q3e QYk.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma Yj3N(X:word 64->N->Prop)m0(s:S)bs pl rows n bo arr tx log buf cell directory floor(area:word 64->N->Prop):YKT X s bs pl rows n bo arr tx log buf cell directory floor ->YsW X m0 s bs pl rows n bo arr tx log buf ->
(forall b l,Ypp X b l ->area b l) ->Yih s(YcS area).
Proof.
intros(hp&ps&rs&zs&Dir&_&_&_&_&_&Guard) (_&_&Index&h1&H1&_& (os&fs&Bo&Tx&Gr&_))Avoid h dir H Name.
pose proof Dir as(Hp&Nm&Low&Bound&Bix&Lists).
unfold Yo in H,H1,Hp;rewrite Hp in H,H1;injection H as<-;injection H1 as<-.
rewrite Nm in Name;injection Name as<-.
exists hp,ps,rs,zs;split;[exact Dir|split;[|split]].
- intros b len Piece;split;[exact(proj2(proj2(Ynk s hp directory ps rs zs Dir b len Piece)))|].
apply Avoid;intros c k In;destruct(Guard c k In)as(Cov&Rows&Zones).
exact(YCc s hp directory ps rs zs c k Lists Cov Rows Zones b len Piece).
- intros q Nq Rq b len Seg;split;[exact(proj2(Yde s hp q b len Rq Seg))|].
destruct(Index hp os fs Hp Bo Tx Gr)as(r&Nr&_&_&Rr&_&_&Sep).
assert(E:q=r).
{ refine(Ya8 s hp hp q r(YaQ _ _ _ Rq)(YaQ _ _ _ Rr)_);rewrite Nr in Nq;injection Nq;auto. }
subst q;apply Avoid;intros c k In.
pose proof(YRu X r Sep c k b len In Seg);unfold YiP,YV in*;tauto.
- intros ad Rec k;refine(YD6 s(zs ad k)_ ad _ _ _(catalog_lists _ _ _ _ _ Lists ad Rec k)).
intros b len Z;split;[exact(catalog_limit _ _ _ _ _ Lists ad k b len Rec Z)|].
apply Avoid;intros c q In;destruct(Guard c q In)as(_&_&Zones);exact(Zones ad k b len Rec Z).
Qed.
 
Definition Yj3O(bs arr b:word 64)(k:N):=b=(YE bs+n2w 52)%w/\k=w2n arr+128-(w2n(YE bs)+52).
 
Theorem Yj3P(fin:S)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet top ws pl0 msg0:word 64)item st old fresh peers(Y Q:word 64->N->Prop)m0 m1 m2:let owns:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
Yo fin top ->aligned 3 top ->w2n top<=w2n Yz ->w2n tx+72<=w2n top ->FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals fin)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaR fin bs)(block_rows++[YaF])old ->List.Forall2(YaR fin tx)tx_rows fresh ->List.NoDup(map Yx(old++fresh)) ->YdQ fin top owns(old++fresh) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top) ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yj31 Y packet fin bs pl rows n bo arr tx log buf cell dir floor ->YKT Q fin bs pl rows n bo arr tx log buf cell dir floor ->YsW Q m0 fin bs pl rows n bo arr tx log buf ->YsW(Yiwu ws bs item)m1 fin bs pl rows n bo arr tx log buf ->YsW(Yj3O bs arr)m2 fin bs pl rows n bo arr tx log buf ->YaC fin ws item ->Yg9 fin ws bs pl0 msg0 Y item ->YFj fin bs ->FLOOKUP(globals fin)YbC=Some(ValWord buf) ->FLOOKUP(globals fin)(Yag true)=Some(ValWord(Yx st)) ->Yau st=60 ->YaB fin top st ->w2n arr+128<=w2n(Yx st) ->(forall c l,YZ st c l ->Y c l/\Q c l) ->List.NoDup(map Yx peers) ->
(forall q,List.In q peers ->YaB fin top q/\Yaw(YZ st)q/\Yaw(YxS bs item)q/\
forall c l,YZ q c l ->w2n arr+128<=w2n c/\w2n buf+64<=w2n c/\w2n c+l<=w2n tx/\Y c l/\Q c l) ->
(forall q r,List.In q peers ->List.In r peers ->Yx q<>Yx r ->Yaw(YZ r)q) ->
(forall later:word 64,w2n top<=w2n later ->YtO fin top bs later old(fresh++peers)) ->
(forall q,List.In q fresh ->Yau q=32 ->Yzz fin bs(Yx q) ->False) ->YQ9 fin bs arr.
Proof.
intros owns Ht Al Cap Room Bs Ts Rows Fresh ND Grp Bounds Low88 BsKey KeyBo BoArr ArrBuf BufTx Reg Guard BesQ BesC BesG Live Data Header KeyB
NameS WidthS ReadyS LowS InS NDp Peers Pairs Inners NoFresh.
pose proof Reg as(h0&ps&rs&zs&Dir0&Snap0&Ix0&Fl&FlTop&WR&X& (YX&Held&Xbuf&X88) &origin&registry&regions&Group&Accounts&Priv0).
assert(h0=top)by(pose proof(proj1 Dir0)as P;unfold Yo in P,Ht;rewrite Ht in P;now injection P);subst h0.
set(P:=Yyg fin top dir registry regions X packet).
pose proof(Yivr X origin fin top registry regions packet dir Group Accounts)as Span;fold P in Span.
assert(InP:P packet 96)by(right;split;reflexivity).
assert(LowP:forall c l,P c l ->w2n arr+128<=w2n c).
{ intros c l J;destruct(Span c l J)as(A1&A2&A3&A4);pose proof(A4 _ _ X88)as A5.
unfold YV in A5;change(w2n(n2w 88:word 64))with 88 in A5;lia. }
assert(RowsQ:forall r,List.In r(old++fresh) ->Yaw Q r).
{ destruct BesQ as(_&_&_&h1&H1&_&o1&f1&B1&T1&G1&Sep).
destruct(Yp3 fin top h1 bs tx _ _ old fresh o1 f1 _ _ Rows Fresh Grp B1 T1 G1)as(<- & <-).
intros r I;exact(YRu Q r(Sep r I)). }
assert(RowsC:forall r,List.In r(old++fresh) ->Yaw(Yiwu ws bs item)r).
{ destruct BesC as(_&_&_&h1&H1&_&o1&f1&B1&T1&G1&Sep).
destruct(Yp3 fin top h1 bs tx _ _ old fresh o1 f1 _ _ Rows Fresh Grp B1 T1 G1)as(<- & <-).
intros r I;exact(YRu _ r(Sep r I)). }
assert(RowsG:forall r,List.In r(old++fresh) ->Yaw(YCl bs arr)r).
{ destruct BesG as(_&_&_&h1&H1&_&o1&f1&B1&T1&G1&Sep).
destruct(Yp3 fin top h1 bs tx _ _ old fresh o1 f1 _ _ Rows Fresh Grp B1 T1 G1)as(<- & <-).
intros r I b k c l(-> & ->)Seg.
pose proof(YRu _ r(Sep r I)_ _ c l(conj eq_refl eq_refl)Seg)as A1.
destruct(proj1 Grp r I)as(Rr&Own).
pose proof(Own(YE bs)64 c l ltac:(left;unfold Ybq,journal_output_regions,YKw,Ycvq;tauto)Seg)as A2.
pose proof(YYx fin top r c l Rr Seg)as Len.
assert(Off:w2n(YE bs+n2w 52)%w=w2n(YE bs)+52)by(apply Yq;pose proof(w2n_lt arr);lia).
unfold YV,Yc6 in*;rewrite Off in A1;lia. }
set(own0:=fun b k=>(b=bs/\k=80) \/(b=tx/\k=72) \/(b=(n2w 88:word 64) /\k=w2n bs+80-88) \/P b k \/YZ st b k \/YxS bs item b k).
assert(Ob:forall b k,(b=bs/\k=80) \/(b=tx/\k=72) \/(b=(n2w 88:word 64) /\k=w2n bs+80-88) ->owns b k)by(intros b k[E|[E|E]];[left;left;exact E|right;exact E|left;unfold Ybq;tauto]).
assert(CacheUp:forall b k,YxS bs item b k ->w2n arr+128<=w2n top/\88<=w2n b/\24<=k/\w2n b+k<=w2n top).
{ intros b k(Seg&_).
destruct BesC as(_&_&_&h1&H1&Fit1&_).
unfold Yo in H1,Ht;rewrite Ht in H1;injection H1 as<-.
pose proof(Fit1 b k(or_intror Seg));lia. }
assert(ReadyO:forall r,List.In r(old++fresh) ->YaB fin top r)by(intros r I;exact(proj1(proj1 Grp r I))).
assert(HeldR:forall r,List.In r(old++fresh) ->forall c l,YZ r c l ->X c l)by(exact(proj1 Held top old fresh Ht Rows Fresh Grp)).
assert(HeadIn:forall q:table_instance,YZ q(Yx q)88)by(intros q;left;split;reflexivity).
assert(Top:YhE fin top own0 bs tx arr old(fresh++peers)).
{ refine(conj Ht(conj Al(conj Cap(conj Bs(conj Ts(conj Rows(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))))))))).
- intros spec I;destruct(row_member fin tx tx_rows fresh spec Fresh I)as(q&J&R);exists q;split;[apply in_or_app;left;exact J|exact R].
- intros r I;exact(ReadyO r(in_or_app _ _ _(or_introl I))).
- rewrite List.app_assoc;split.
+intros r I;apply in_app_or in I as[I|I].
*split;[exact(YaQ _ _ _(ReadyO r I))|].
intros b k c l[E|[E|[E|[J|[J|J]]]]]Seg.
-- exact(proj2(proj1 Grp r I)b k c l(Ob b k(or_introl E))Seg).
-- exact(proj2(proj1 Grp r I)b k c l(Ob b k(or_intror(or_introl E)))Seg).
-- exact(proj2(proj1 Grp r I)b k c l(Ob b k(or_intror(or_intror E)))Seg).
-- pose proof(proj2(proj2(proj2(Span b k J)))c l(HeldR r I c l Seg));unfold YV in*;tauto.
-- exact(RowsQ r I b k c l(proj2(InS b k J))Seg).
-- exact(RowsC r I b k c l(or_intror(proj1 J))Seg).
*destruct(Peers r I)as(Rq&Sq&Cq&Fq).
split;[exact(YaQ _ _ _ Rq)|].
intros b k c l[(-> & ->)|[(-> & ->)|[(-> & ->)|[J|[J|J]]]]]Seg;destruct(Fq c l Seg)as(A1&A2&A3&A4&A5).
-- left;lia.
-- right;lia.
-- left;change(w2n(n2w 88:word 64))with 88;lia.
-- pose proof(proj2(proj2(proj2(Span b k J)))c l(YX c l A4));unfold YV in*;tauto.
-- exact(Sq b k c l J Seg).
-- exact(Cq b k c l J Seg).
+intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
*exact(proj2 Grp r q I J Ne).
*intros b k c l Sq Sr;exact(RowsQ r I b k c l(proj2(proj2(proj2(proj2(proj2(proj2(proj2(Peers q J)))b k Sq)))))Sr).
*apply YBD;intros b k c l Sr Sq;exact(RowsQ q J b k c l(proj2(proj2(proj2(proj2(proj2(proj2(proj2(Peers r I)))b k Sr)))))Sq).
*exact(Pairs r q I J Ne).
- rewrite List.app_assoc,List.map_app;apply List.NoDup_app;[exact ND|exact NDp|].
intros a I J;apply in_map_iff in I as(r& <- &I);apply in_map_iff in J as(q&E&J).
pose proof(RowsQ r I _ _ _ _(proj2(proj2(proj2(proj2(proj2(proj2(proj2(Peers q J)))_ _(HeadIn q))))))(HeadIn r))as A.
rewrite E in A;unfold YV in A;lia.
- rewrite List.app_assoc;intros r I;apply in_app_or in I as[I|I];[exact(RowsG r I)|].
intros b k c l(-> & ->)Seg;pose proof(proj2(proj2(proj2(Peers r I)))c l Seg);unfold YV,Yc6;left;lia.
- intros b k[E|[E|[E|[J|[J|J]]]]].
+exact(Bounds b k(Ob b k(or_introl E))).
+exact(Bounds b k(Ob b k(or_intror(or_introl E)))).
+exact(Bounds b k(Ob b k(or_intror(or_intror E)))).
+destruct(Span b k J)as(A1&A2&A3&_);auto.
+pose proof(YYx fin top st b k ReadyS J);destruct(Yde fin top st b k ReadyS J);lia.
+exact(proj2(CacheUp b k J)).
- lia.
- lia.
- lia.
- left;split;reflexivity.
- right;left;split;reflexivity. }
assert(Cover:YBC fin bs X).
{ intros h1 r H1 R1 Which b len Seg;unfold Yo in H1,Ht;rewrite Ht in H1;injection H1 as<-;change(Yo fin top)in Ht.
destruct Which as[C|N1];[|exact(proj2 Held top r Ht N1 R1 b len Seg)].
destruct(row_member fin bs _ old YaF Rows ltac:(apply in_or_app;right;left;reflexivity))as(q&J& ((_&Cq) &_)).
change(Yj fin bs 72=Word(Yx q))in Cq;rewrite C in Cq;injection Cq as Cq.
assert(Rq:YaB fin top q)by(apply ReadyO,in_or_app;left;exact J).
rewrite(Ya8 fin top top r q(YaQ _ _ _ R1)(YaQ _ _ _ Rq)Cq)in Seg.
exact(HeldR q(in_or_app _ _ _(or_introl J))b len Seg). }
assert(FitR:forall b k,Yj37 registry regions b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n top).
{ intros b k J.
assert(PR:Yu6 registry regions X b k)by(destruct J as[J|(p&r&I&Seg)];[left;exact J|right;right;exists p,r;split;[exact I|left;exact Seg]]).
exact(YeNl X origin fin top registry regions packet Group b k PR). }
pose proof BesQ as(_&BufQ&IxQ&h2&H2&FitQ&_).
assert(h2=top)by(unfold Yo in H2,Ht;rewrite Ht in H2;now injection H2);subst h2.
assert(Reads:YdK fin dir(Ypp(Yj37 registry regions))).
{ exists top,ps,rs,zs;split;[exact Dir0|].
destruct(Yir1 origin fin top dir ps rs zs bs X registry regions packet(Ypp(Yj37 registry regions))Group Accounts Dir0 Priv0 Cover(fun b len A=>A))as(A1&A2&A3).
split;[intros b len J;exact(proj2(A1 b len J))|split].
- intros q N1 R1 b len J;exact(proj2(A2 q N1 R1 b len J)).
- intros ad Rec k;exact(YD6 fin _ _ ad _ _(fun b len J=>proj2 J)(A3 ad Rec k)). }
pose proof(Yj38 fin bs pl rows n bo arr tx log buf cell dir floor top registry regions Q Ht
ltac:(exists top,ps,rs,zs;exact(conj Dir0(conj Snap0(conj Ix0(conj Fl(conj FlTop WR))))))ltac:(intros b k[J|J];[exact(FitR b k J)|exact(FitQ b k J)])Reads(Yj36 Q m0 fin bs pl rows n bo arr tx log buf cell dir floor Guard BesQ))as(h1&parts&records&zones&Dir&_&_&_&_&_&Prot).
assert(h1=top)by(pose proof(proj1 Dir)as P1;unfold Yo in P1,Ht;rewrite Ht in P1;now injection P1);subst h1.
pose proof(Yj39 registry regions Q parts records zones Prot)as Private.
assert(DataX:Yg9 fin ws bs pl0 msg0 X item).
{ destruct Data as(D1&D2&D3&D4&D5&D6&D7&D8);exact(conj D1(conj D2(conj D3(conj D4(conj D5(conj D6(conj D7(fun b l J=>YX b l(D8 b l J))))))))). }
assert(PackLow:w2n bs+80<=w2n packet)by(pose proof(LowP packet 96 InP);lia).
exists ws,item,buf,fin,top,dir,origin,packet,registry,regions,records,zones,X.
refine(conj Live(conj KeyB(conj Header(conj _(conj _(conj _ _)))))).
- exists ws,pl0,msg0.
refine(conj Group(conj Accounts(conj Private(conj DataX(conj X88(conj(proj1(proj2 Dir))(conj _(conj eq_refl(conj eq_refl _))))))))).
+intros t1 P1;unfold Yo in P1,Ht;rewrite Ht in P1;injection P1 as<-;lia.
+intros b l a _ _;reflexivity.
- exists parts.
refine(conj Xbuf(conj Cover(conj _(conj _(conj Dir(conj(fun area R=>R)(conj _(conj _(conj _ _))))))))).
+intros h1 ac s1 H1 N1 N2 R1 R2;unfold Yo in H1,Ht;rewrite Ht in H1;injection H1 as<-;change(Yo fin top)in Ht.
rewrite NameS in N2;injection N2 as N2.
rewrite<-(Ya8 fin top top st s1(YaQ _ _ _ ReadyS)(YaQ _ _ _ R2)N2).
destruct(IxQ top old fresh Ht Rows Fresh Grp)as(r&Nr&_&_&Rr&_&_&Sep).
rewrite Nr in N1;injection N1 as N1.
rewrite<-(Ya8 fin top top r ac(YaQ _ _ _ Rr)(YaQ _ _ _ R1)N1).
apply YBD;intros b k c l J Seg;exact(YRu Q r Sep b k c l(proj2(InS b k J))Seg).
+intros ix N1 R1 b k c l(-> & ->)Seg;rewrite NameS in N1;injection N1 as N1.
rewrite<-(Ya8 fin top top st ix(YaQ _ _ _ ReadyS)(YaQ _ _ _ R1)N1)in Seg.
pose proof(BufQ c l(proj2(InS c l Seg)));unfold YV in*;tauto.
+intros h1 r H1 R1 N1;exists h1;auto.
+intros h1 r H1 N1 R1;exists h1;auto.
+exists st;split;[exact NameS|split;[exact WidthS|split;[exact ReadyS|]]].
intros b l J;exact(Prot b l(or_intror(proj2(InS b l J)))).
+intros bound H1 _;unfold Yo in H1,Ht;rewrite Ht in H1;injection H1 as<-;change(Yo fin top)in Ht.
exists st;refine(conj NameS(conj WidthS _)).
destruct(Yiqh fin origin fin fin bs arr top packet top top old(fresh++peers)own0 tx ws item st registry regions X
Group ReadyS(fun b k J=>YX b k(proj1(InS b k J)))LowS ltac:(lia)ltac:(lia)PackLow ltac:(lia)ltac:(lia)Top
ltac:(right;right;right;left;exact InP)(fun b k J=>or_intror(or_intror(or_intror(or_intror(or_introl J)))))
(fun b l a _ _=>eq_refl)eq_refl eq_refl NameS Header Live(fun a _ _=>eq_refl))as(A&B).
exact(conj A(conj B(conj LowS(fun b k J=>YX b k(proj1(InS b k J)))))).
- intros t1 P1;unfold Yo in P1,Ht;rewrite Ht in P1;injection P1 as<-;change(Yo fin top)in Ht.
exact(Yivt fin origin fin fin bs arr top packet top dir registry regions X ws pl0 msg0 item top old(fresh++peers)own0 tx ws
Group Accounts DataX X88 ltac:(lia)Low88 PackLow ltac:(lia)ltac:(lia)Top ltac:(right;right;right;left;exact InP)
(fun b k J=>or_intror(or_intror(or_intror(or_introl(or_introl J)))))Live(fun a _ _=>eq_refl)).
- exists fin,top,old,(fresh++peers),own0,tx.
refine(conj Top(conj _(conj _(conj Inners(conj _(conj eq_refl(conj eq_refl(conj(fun _ _=>eq_refl)(conj(fun _ _ _ _ _ _ _ _=>eq_refl)_))))))))).
+right;right;left;split;reflexivity.
+intros b k J;right;right;right;right;right;exact J.
+intros t1 P1;unfold Yo in P1,Ht;rewrite Ht in P1;injection P1 as<-;lia.
+intros q I W R T;apply in_app_or in I as[I|I];[destruct(NoFresh q I W T)|].
destruct(Peers q I)as(Rq&Sq&Cq&Fq).
split;[|split].
*intros c l Seg;destruct(Fq c l Seg)as(A1&A2&A3&A4&A5);split;[exact A1|split;[exact A2|]].
exact(Yj3N Q m0 fin bs pl rows n bo arr tx log buf cell dir floor _ Guard BesQ(fun b k A=>A c l A5)).
*intros b k c l J Seg;pose proof(proj2(proj2(proj2(Span b k J)))c l(YX c l(proj1(proj2(proj2(proj2(Fq c l Seg)))))));unfold YV in*;tauto.
*intros h1 ix H1 N1 R1;unfold Yo in H1,Ht;rewrite Ht in H1;injection H1 as<-.
rewrite NameS in N1;injection N1 as N1.
rewrite<-(Ya8 fin top top st ix(YaQ _ _ _ ReadyS)(YaQ _ _ _ R1)N1);exact Sq.
Qed.
End Qcog.
Module Qcoh.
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
Import SourceSemantics.
Import words alignment.
Import QDK QU3 QXK QMm QWo Qez QawA Q2N QG8 Q1k Q1Q Qaag QjS QgT Qb2w Qcp QeQ Qb9 Qw5 Qb90 Qatr.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QgN Qdc QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl QdA QfX Qao Qcs Qcn Qco Qau QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qkt QbP QVh Qar QauU Qep Qauf Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx Qeb QbQ QcC QeW Qfp Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly QfF Qbm QaB Qfs Qaw Qv2 QnK Qb3 QvB Qfn QaX QiH Qcy QAe Qdm QeK Qbc Qam Q0O QLV Qbe QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA Q5O QgJ Q8C Qaz Qatz Qau1 Qau3 QA4 Qq7 QkB QsL Qoh Qfc Qau7 QaV Qgs Qai QfD Qha Qg3 QaN QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qbi Qf3 QbC QbE QfC Qay QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw Qa4 Qaj QcU QeB Qd4 Qbj QdQ Qem Qav Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD QfV Qh3 Qgr QiS Qau6 QRX Q7c Qdd Qasl Qkn Qcz Qj5 QauV Qasq Qxz QLz QyJ QaI Qarv Qaql Qk4 QX8 QlG Qasr Qast Qbh Ql7 Qbg Qbf Qasu Qau8 Qau9 QauA Qi3 QMQ Qiw QauB Qjs QdW QBD QZE QDP QsV Qau2 QCn QY1 Qog QY8 QsO Qd8 QZq QY9 QeE Qaug Qauh Qaui Qauj Qig Qauk QsG Qaul Qaum QXQ Qats QauE Qgn Qgc Qcj QiQ QauC Qfd Q0i Qvj QauF QauD QauW Qau5 QapK Q1l.
Import QPp.
Open Scope N_scope.
Local Abbreviation Yg0:=(YhH false).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
 
Definition Yj3Q {F}(m0:word 64->word_lab 64)(br:table_instance)(s:state 64 F)bs:=exists hp,Yo s hp/\Yan s bs 32(Yx br) /\YaB s hp br/\
Yiw1(YZ br)m0 s.
Definition outer_row:=Build_record_table 32 20 24 32.
Lemma Yj3R:List.In outer_row(block_rows++[YaF]).
Proof. apply in_or_app;left;unfold outer_row,block_rows;cbn[List.In];tauto. Qed.
Lemma Yj3S {F}m0 br(s t:state 64 F)bs:Yl t=Yl s ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof. intros E R;change(Yj3Q m0 br(Yl t)bs);rewrite E;exact R. Qed.
Lemma Yj3T {F}m0 br(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Yj3Q m0 br s bs ->Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall r,List.In r old ->Yj s bs 32=Word(Yx r) ->forall x,YB bs 80 x \/(exists b len,YZ r b len/\YB b len x) ->memory t x=memory s x) ->Yj3Q m0 br t bs.
Proof.
intros owns(h&H&Slot&R&W)(h0&old&fresh&H0&_&_&BsFit&TxFit&_&_&Block&Tx&_&Gr&_)Hp Ht Grow Dom Byte Keep.
unfold Yo in H,H0,Hp;rewrite Hp in H,H0;injection H as<-;injection H0 as<-.
destruct(Ybn s bs _ _ outer_row Block Yj3R)as(pre&r&post&E& (Sq&_)).
assert(In:List.In r old)by(rewrite E;apply in_elt).
destruct(Y4k s hp _ _ Gr)as(IG&_).
assert(Id:br=r).
{ apply(Ya8 s hp hp br r(YaQ s hp br R)(proj1(IG r ltac:(apply in_or_app;left;exact In)))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;change(Yj s bs 32=Word(Yx r))in Q;rewrite Q in V;injection V;auto. }
subst r;pose proof(Keep old fresh Block Tx Gr br In(proj2 Slot))as K.
exists stop;split;[exact Ht|split;[|split]].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yj;rewrite K;[exact(proj2 Slot)|left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- destruct R as(L&Wd&Wide&Content);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
refine(YfL s t hp stop _ _ _(table_lanes br)_ Content Grow Wd eq_refl Dom Byte _).
intros b len a Seg C;apply K;right;exists b,len;auto.
- intros b len a Seg C;rewrite K;[exact(W b len a Seg C)|right;exists b,len;auto].
Qed.
Theorem Yj3U {F}m0 br(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
(in_block=true ->record_offset row<>32) ->let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->Ya1 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof.
intros Off owns Low G Member Slot M T K V Fit Query Run Link.
pose proof G as(hp&old&fresh&H&Al&Max&BsFit&TxFit&_&_&Block&Tx&ND&Gr&Bounds).
assert(Here:exists pre target post,old++fresh=pre++target::post/\YaR s(if in_block then bs else tx)row target).
{ destruct in_block.
- destruct(Ybn s bs _ old row Block Member)as(p&q&r&E&Rep);exists p,q,(r++fresh);split;[rewrite E,<-app_assoc;reflexivity|exact Rep].
- destruct(Ybn s tx _ fresh row Tx Member)as(p&q&r&E&Rep);exists(old++p),q,r;split;[rewrite E,<-app_assoc;reflexivity|exact Rep]. }
destruct Here as(pre&target&post&Eq& ((_&Ptr) &Size&_)).
rewrite Slot in Ptr;injection Ptr as ->.
pose proof ND as Unique;rewrite Eq in Unique.
assert(Ne:forall q,List.In q(pre++post) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx post)(Yx target)Unique);rewrite<-map_app,E;apply in_map;exact I. }
assert(Split:forall q,List.In q(old++fresh) ->Yx q<>Yx target ->List.In q(pre++post)).
{ intros q I E;rewrite Eq in I;apply in_app_or in I as[I|[I|I]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
assert(Q:forall x,Ycz key(Yau target)x ->exists b len,Ym0 owns(pre++post)b len/\YB b len x).
{ rewrite Size;intros x Kx;destruct(Query hp old fresh Block Tx Gr x Kx)as(b&len& [O|(q&I&E&Seg)] &C);exists b,len;split;auto;[left;exact O|right;exists q;split;[exact(Split q I E)|exact Seg]]. }
destruct(YcTm s t hp owns target(pre++post)key value ret(YczJ s hp owns(old++fresh)(target::pre++post)ltac:(intros q I;rewrite Eq;exact(proj2(middle_members pre post target q)I))Gr)Ne Bounds Q ltac:(rewrite Size;exact Fit)H Al Max M T K V Run)as(stop&new&P&_&Span&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(OwnBs:owns(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;auto 12).
pose proof Link as(h&Ph&Slot0&R&_).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
assert(Other:Yx br<>Yx target).
{ intro Same.
destruct(Ybn s bs _ _ outer_row Block Yj3R)as(p1&q&p2&E1& (Sq&_)).
assert(Aq:Yx br=Yx q)by(pose proof(proj2 Sq)as Q1;pose proof(proj2 Slot0)as V1;change(Yj s bs 32=Word(Yx q))in Q1;rewrite Q1 in V1;injection V1;auto).
destruct in_block.
- assert(NDold:List.NoDup(map Yx old))by(rewrite map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Ybn s bs _ old row Block Member)as(p3&q3&p4&E3& (S3&_)).
refine(Yf59 s bs _ old Block NDold row outer_row _ _ Member Yj3R(Off eq_refl)S3 _ _);[exact Sq|].
pose proof(proj2 S3)as Q3;rewrite Slot in Q3;injection Q3 as Q3;congruence.
- destruct(Ybn s tx _ fresh row Tx Member)as(p3&q3&p4&E3& (S3&_)).
pose proof(proj2 S3)as Q3;rewrite Slot in Q3;injection Q3 as Q3.
rewrite E1,E3,<-!app_assoc,map_app in ND;cbn[app map]in ND.
apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;right;rewrite map_app;apply in_or_app;right.
rewrite map_app;apply in_or_app;right;left;congruence. }
refine(Yj3T m0 br s t bs pl rows n bo arr tx log builder hp stop Link G H P(proj1 Span)Dom Byte _).
intros xs ys X1 Y1 All r In Sr x Own.
destruct(Yp3 s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X1 Y1 All)as(<- & <-).
destruct Own as[Cell|(b&len&Seg&Cell)].
+apply(Keep _ _ _(or_introl OwnBs));unfold YB in*;change(w2n(n2w 88:word 64))with 88;lia.
+apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact Cell].
apply Split;[apply in_or_app;left;exact In|].
pose proof(proj2 Slot0)as S0;rewrite Sr in S0;injection S0 as S0;congruence.
Qed.
Theorem Yj3V {F}m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log builder br0 tr dst src ret:88<=w2n bs ->mapped initial ->reached QG.entry_call initial union_body s ->Ya1 s bs pl rows n bo arr tx log builder ->List.In br0(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br0=record_key_size tr ->Yj s bs(record_offset br0)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->record_offset br0<>32 ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof.
intros Low M At G Bin Tin Sizes D S Dst Src Run Off Link.
pose proof G as(hp&old&fresh&H&Al&Limit&BsFit&TxFit&_&_&Block&Tx&Unique0&Gr&Bounds).
destruct(Ybn s bs _ _ br0 Block Bin)as(pre&item&post&OldEq& ((Ddom&Dptr) &Dsize&_)).
destruct(Ybn s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
pose proof Dptr as Dp;pose proof Sptr as Sp.
rewrite D in Dp;injection Dp as Di;rewrite S in Sp;injection Sp as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;pose proof Gr as Group;rewrite ListEq in Group,Unique.
destruct(YeI1 initial s hp _ pre item(post++fresh)other
M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Unique Bounds t ret H Al Limit Group Run)as(stop&arrays&Ptr&_&Span&_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(NDold:List.NoDup(map Yx old))by(rewrite map_app in Unique0;exact(List.NoDup_app_remove_r _ _ Unique0)).
pose proof(Bounds(n2w 88)(w2n bs+80-88)ltac:(left;unfold Ybq;auto 12))as B0;change(w2n(n2w 88:word 64))with 88 in B0.
refine(Yj3T m0 br s t bs pl rows n bo arr tx log builder hp stop Link G H Ptr(proj1 Span)Dom Byte _).
intros xs ys X1 Y1 All r In Sr x Own.
destruct(Yp3 s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X1 Y1 All)as(<- & <-).
destruct Own as[Cell|(b&len&Seg&Cell)].
- apply(Keep(n2w 88)(w2n bs+80-88)x);[left;left;unfold Ybq;auto 12|unfold YB in*;change(w2n(n2w 88:word 64))with 88;lia].
- apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact Cell].
assert(Ne:Yx item<>Yx r).
{ refine(Yf59 s bs _ old Block NDold br0 outer_row _ _ Bin Yj3R Off(conj Ddom Dptr)_).
destruct Link as(h&_&Slot0&_);pose proof(proj2 Slot0)as S0;rewrite Sr in S0;injection S0 as S0.
change(Yan s bs 32(Yx r));rewrite S0;exact Slot0. }
assert(I:List.In r(pre++item::(post++fresh)))by(rewrite<-ListEq;apply in_or_app;left;exact In).
apply in_app_or in I as[I|[I|I]];[apply in_or_app;auto|congruence|apply in_or_app;auto].
Qed.
Theorem Yj3W {F}m0 br(s t:state 64 F)p buf bs pl rows n bo arr tx log:YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof.
intros Piece M K Low Hi Group Run Link.
destruct(YLJ s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
pose proof Group as(hp&xs&ys&H&_&_&_&TxFit&_).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(QRX.active_key_region bs pl rows n log bo arr(BuilderKeyBuffer buf)tx buf eq_refl Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yj3T m0 br s t bs pl rows n bo arr tx log _ hp hp Link Group H _(N.le_refl _)D Byte _);[unfold Yo;rewrite Same;exact H|].
intros old fresh B T Gr q In _ a Own;apply Around;destruct Own as[Cell|(b&len&Seg&Cell)];[unfold YB in Cell;lia|].
pose proof(proj2(proj1 Gr q ltac:(apply in_or_app;left;exact In))_ _ _ _ Region Seg);unfold YV in*;unfold YB in Cell;lia.
Qed.
Theorem Yj3X {F}m0 br(s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 s bs pl rows n bo arr tx log builder ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof.
intros buf Lo End Group Gl Dom Byte W Link.
pose proof Group as(hp&xs&ys&H&_).
refine(Yj3T m0 br s t bs pl rows n bo arr tx log _ hp hp Link Group H _(N.le_refl _)Dom Byte _);[unfold Yo;rewrite Gl;exact H|].
intros old fresh B T Gr q In _ a Own;apply W;destruct Own as[Cell|(b&len&Seg&Cell)];[unfold YB in Cell;lia|].
pose proof(proj2(proj1 Gr q ltac:(apply in_or_app;left;exact In))buf 64 b len ltac:(apply QgJ.active_key_region)Seg);unfold YV in*;unfold YB in Cell;lia.
Qed.
Theorem Yj3Y m0 br input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yj3Q m0 br en bs ->Yj3Q m0 br last bs.
Proof.
intros D start At Nib Nlo U P G Floor Run Time Link.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&_&_&Hp&_&Hi&BsFit&TxFit&_).
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Yhw after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yj3T m0 br en last bs pl rows n bo arr tx log builder hp next Link G Hp H(proj1 Span)Dom Byte _).
intros old fresh B T Gr q In _ a Own.
assert(Range:w2n bs<=w2n a/\w2n a+8<=w2n hp).
{ destruct Own as[Cell|(b&len&Seg&Cell)];[unfold YB in Cell;lia|].
destruct(proj1 Gr q ltac:(apply in_or_app;left;exact In))as(Ready&Ap);pose proof(Yde en hp q b len Ready Seg)as Sp.
destruct Ready as(Base&Wd&Wide&Content);pose proof(Yhi en hp _ _ _ _ Content Base Wide b len Seg)as Sz.
pose proof(Ap(n2w 88)(w2n bs+80-88)b len ltac:(left;unfold Ybq;auto 12)Seg)as Aw.
unfold YV in Aw;change(w2n(n2w 88:word 64))with 88 in Aw;unfold YB in Cell;lia. }
apply(YjW en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At Hp Hi(proj2 Range)Nib);try assumption;lia.
Qed.
Theorem Yj3Z {F}X m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yg0 s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya1 s bs pl rows n bo arr tx log region ->evaluate(Yg0,s)=(Some(panSem.Return rv),t) ->YsW X m0 s bs pl rows n bo arr tx log buf ->Yj3Q m0 br s bs ->Yj3Q m0 br t bs.
Proof.
intros region M Base Root Low Before Hi Align KB Group Run(Words0&Gap&Index&hp&Hp&Fits&Snapshot)Link.
pose proof Group as Active.
destruct Group as(h&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(Index hp old fresh Hp B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(pinned:=YMr bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/X b len).
assert(Sep:Yaw(Yuu owns buf)r).
{ intros b k c len[[O|Piece]|O]Seg.
- exact(Apart b k c len O Seg).
- exact(YRu X r SeparatedRanges b k c len Piece Seg).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,Yuu owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(Yhi s hp _ _ _ _ Content L Wide b k Seg).
- exact(Fits b k Piece).
- unfold sourceBase in Low;lia. }
destruct(YeDi initial s t hp r buf rv owns M Base Root Hp A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x[Bcell|[Tcell|(q&b&k&In&Seg&Cell)]].
- apply(Words(n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold YB in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold YB in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold YB in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:Ydo(Ybq bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold Ybq,region;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YV in*;unfold YB in Cell;lia. }
refine(Yj3T m0 br s t bs pl rows n bo arr tx log region hp top Link Active Hp Ptr(proj1 Span)D Byte _).
intros xs ys X1 Y1 All r0 In0 _ a Own.
destruct(Yp3 s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;destruct Own as[Own|(b0&len&Seg&Cell)];[left;exact Own|].
right;right;exists r0,b0,len;split;[apply in_or_app;left;exact In0|auto].
Qed.
Theorem Yj3a {F}X m0 br(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y10 pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya1 u bs pl rows n bo arr tx log builder ->YqP u bs pl rows n bo arr tx log builder buf segments records zones ->Ywl u tx pins ->YcM u hp directory segments records zones ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones bs 80 ->Ycx segments records zones tx 72 ->Ycx segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->
(forall b len,X b len ->Ycx segments records zones b len) ->YsW X m0 u bs pl rows n bo arr tx log buf ->Yj3Q m0 br u bs ->Yj3Q m0 br z bs.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand Guard(Words0&Gap&IndexX&front0&Hp0&Fits&SnapX)Link.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7V)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QE3.YQo)by(cbn[QE3.YQo map List.In]in*;tauto).
pose proof(Ye9M f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:YjY[]cmd=true/\Yhm cmd=true/\excludes_site Yl1 Ymb cmd=true/\
keeps_key(strlit "bs")Ydm cmd=true/\keeps_key(strlit "ts")YAa cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)
|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yi guestFn_add_code_change)
|lookup_merge_table_body Look(Yi guestFn_add_storage_write)
|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yi guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yhw cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:Ygg u).
{ exists hp;split;[exact H|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(cmd,u)
(Yn _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
destruct(IndexX hp old fresh H B T Gr)as(r' &Name' &_&_&Ready' &Apart' &Scratch' &SepX).
assert(Er:r=r').
{ apply(Y6h u hp hp);[exact(YaQ u hp r Ready)|exact(YaQ u hp r' Ready')|].
rewrite Name in Name';injection Name' as E;exact E. }
subst r'.
unfold Yo in Hp0;rewrite H in Hp0;injection Hp0 as<-.
set(held:=fun a=>active_record_cells bs tx(old++fresh)a \/YD2 r a \/exists b len,X b len/\YB b len a).
set(frame:=Y6r held(memory u)).
pose proof Snapshot as(os&fs&O&Fs&Both&SepC).
destruct(Yp3 u hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B T Gr)as(-> & ->).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[(q&len&Seg&Cell)|(q&len&In&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Yde u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- pose proof(Yde u hp r q len Ready Seg);unfold YB in Cell;lia.
- pose proof(Fits q len In);unfold YB in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEr en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEs en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEt en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yz)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Geometry:forall a,cells frame a ->exists b len,Ycx segments records zones b len/\YB b len a).
{ intros a[[Bcell|[Tcell|(q&b' &len&R&Seg&Cw)]]|[(b' &len&Seg&Cw)|(b' &len&In&Cw)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b',len;exact(conj(SepC q R b' len Seg)Cw).
- exists b',len;exact(conj(SeparatedRanges b' len Seg)Cw).
- exists b',len;exact(conj(Guard b' len In)Cw). }
assert(EntryDir:YeAk u frame).
{ refine(YeEd u hp directory key segments(YKK records zones)frame bs pl rows n bo arr tx log builder old fresh(YeAp u hp directory segments records zones Dir)A Bound K Fit Words B T Gr _ _ _).
- intros peer b' len In Sg;assert(R:List.In peer(old++fresh))by(apply in_or_app;right;exact In);exact(proj1(SepC peer R b' len Sg)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj1(YeC9 segments records zones b' len a Pr C0)).
- intros a Ac;destruct(Geometry a Ac)as(b' &len&Pr&C0);exact(proj2(YeC9 segments records zones b' len a Pr C0)). }
assert(Setup:forall x,reached cmd u(Yi guestFn_bal_ensure_account)x ->YeAk x frame)by(intros x Here;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE8 false)x ->YeAi x frame)by(intros x Here;apply YeAl;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeEN start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeEZ cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here). }
refine(Yj3T m0 br u z bs pl rows n bo arr tx log builder hp stop Link Group H Ptr(proj1 Grow)Dom Byte _).
intros xs ys X1 Y1 All r0 In0 _ a Own.
destruct(Yp3 u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X1 Y1 All)as(<- & <-).
apply Keep;left;destruct Own as[Own|(b0&len&Seg&Cell)];[left;exact Own|].
right;right;exists r0,b0,len;split;[apply in_or_app;left;exact In0|auto].
Qed.
End Qcoh.
Module Qcoi.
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
Import SourceSemantics.
Import words alignment.
Import QDK QU3 QXK QMm QWo Qez QawA Q2N QG8 Q1k Qaag QjS QgT Qb2w Qcp QeQ Qb9 Qw5 Qb90 Qatr.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QgN Qdc QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl QdA QfX Qao Qcs Qcn Qco Qau QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qkt QbP QVh Qar QauU Qep Qauf Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx Qeb QbQ QcC QeW Qfp Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly QfF Qbm QaB Qfs Qaw Qv2 QnK Qb3 QvB Qfn QaX QiH Qcy QAe Qdm QeK Qbc Qam Q0O QLV Qbe QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA Q5O QgJ Q8C Qaz Qatz Qau1 Qau3 QA4 Qq7 QkB QsL Qoh Qfc Qau7 QaV Qgs Qai QfD Qha Qg3 QaN QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qbi Qf3 QbC QbE QfC Qay QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw Qa4 Qaj QcU QeB Qd4 Qbj QdQ Qem Qav Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD QfV Qh3 Qgr QiS Qau6 QRX Q7c Qdd Qasl Qkn Qcz Qj5 QauV Qasq Qxz QLz QyJ QaI Qarv Qaql Qk4 QX8 QlG Qasr Qast Qbh Ql7 Qbg Qbf Qasu Qau8 Qau9 QauA Qi3 QMQ Qiw QauB Qjs QdW QBD QZE QDP QsV Qau2 QCn QY1 Qog QY8 QsO Qd8 QZq QY9 QeE Qaug Qauh Qaui Qauj Qig Qauk QsG Qaul Qaum QXQ Qats QauE Qgn Qgc Qcj QiQ QauC Qfd QPp Q0i Qvj QauF QauD QauW Qau5 QapK Q1l.
Import Q1Q Q2p Qcoh.
Open Scope N_scope.
Local Abbreviation Yg0:=(YhH false).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation getcode:=(Yi guestFn_get_code).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
 
Definition YJr {F}(X:word 64->N->Prop)m0 br(s:state 64 F)bs pl rows n bo arr tx log buf:=YsW X m0 s bs pl rows n bo arr tx log buf/\Yj3Q m0 br s bs.
Lemma Yj3b {F}X m0 br(s t:state 64 F)bs pl rows n bo arr tx log buf:Yl t=Yl s ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros E(R&L);exact(conj(Yiw3 X m0 s t bs pl rows n bo arr tx log buf E R)(Yj3S m0 br s t bs E L)).
Qed.
Theorem Yj3c {F}X m0 br(s t:state 64 F)p buf bs pl rows n bo arr tx log:YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros P M K Lo Hi G Run(B&L).
exact(conj(Yiw2 X m0 s t p buf bs pl rows n bo arr tx log P M K Lo Hi G Run B)(Yj3W m0 br s t p buf bs pl rows n bo arr tx log P M K Lo Hi G Run L)).
Qed.
Theorem Yj3d {F}X m0 br(s t:state 64 F)bs pl rows n bo arr tx log buf(in_block:bool)row tab key value ret:
(in_block=true ->record_offset row<>32) ->let owns:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in 88<=w2n bs ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros Off owns Low G Mem Slot M T K V Fit Q Run(B&L).
exact(conj(Yiw5 X m0 s t bs pl rows n bo arr tx log buf in_block row tab key value ret Low G Mem Slot M T K V Fit Q Run B)
(Yj3U m0 br s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)in_block row tab key value ret Off Low G Mem Slot M T K V Fit Q Run L)).
Qed.
Theorem Yj3e X m0 br input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YJr X m0 br en bs pl rows n bo arr tx log buf ->YJr X m0 br last bs pl rows n bo arr tx log buf.
Proof.
intros D start At Nib Nlo U P G Floor High Run Time(B&L).
exact(conj(Yiw7 X m0 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf nib rv D At Nib Nlo U P G Floor High Run Time B)
(Yj3Y m0 br input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Floor Run Time L)).
Qed.
Theorem Yj3f {F}X m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yg0 s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya1 s bs pl rows n bo arr tx log region ->evaluate(Yg0,s)=(Some(panSem.Return rv),t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros region M Base Root Low Before Hi Align KB G Run(B&L).
exact(conj(Yiw8 X m0 initial s t bs pl rows n bo arr tx log buf rv M Base Root Low Before Hi Align KB G Run B)
(Yj3Z X m0 br initial s t bs pl rows n bo arr tx log buf rv M Base Root Low Before Hi Align KB G Run B L)).
Qed.
Theorem Yj3g {F}X m0 br(s t:state 64 F)bs pl rows n bo arr tx log kb:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->(forall b k,X b k ->YV b k buf 52) ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer kb) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->YJr X m0 br s bs pl rows n bo arr tx log kb ->YJr X m0 br t bs pl rows n bo arr tx log kb.
Proof.
intros buf Lo End Early Ap G Gl D Be W(B&L).
exact(conj(Yiw9 X m0 s t bs pl rows n bo arr tx log kb Lo End Early Ap G Gl D Be W B)
(Yj3X m0 br s t bs pl rows n bo arr tx log(BuilderKeyBuffer kb)Lo End G Gl D Be W L)).
Qed.
Theorem Yj3h {F}X m0 br(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y10 pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya1 u bs pl rows n bo arr tx log builder ->YqP u bs pl rows n bo arr tx log builder buf segments records zones ->Ywl u tx pins ->YcM u hp directory segments records zones ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones bs 80 ->Ycx segments records zones tx 72 ->Ycx segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->
(forall b len,X b len ->Ycx segments records zones b len) ->YJr X m0 br u bs pl rows n bo arr tx log buf ->YJr X m0 br z bs pl rows n bo arr tx log buf.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run G Ix Pin Dir Snap O1 O2 O3 Op Guard(B&L).
exact(conj(YiwC X m0 start en b u z bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f vs cmd ls rt rv
M Base Root Floor Before Off Names Look Bsite At Run G Ix Pin Dir Snap O1 O2 O3 Op Guard B)
(Yj3a X m0 br start en b u z bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f vs cmd ls rt rv
M Base Root Floor Before Off Names Look Bsite At Run G Ix Pin Dir Snap O1 O2 O3 Op Guard B L)).
Qed.
Theorem Yj3i {F}X m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log buf br0 tr dst src ret:let builder:=BuilderKeyBuffer buf in let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial union_body s ->Ya1 s bs pl rows n bo arr tx log builder ->List.In br0(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br0=record_key_size tr ->Yj s bs(record_offset br0)=Word dst ->Yj s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->record_offset br0<>32 ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros builder owns Low M At G Bin Tin Sz D S Ds Ss Off Run(B&L).
exact(conj(YiwD X m0 initial s t bs pl rows n bo arr tx log buf br0 tr dst src ret Low M At G Bin Tin Sz D S Ds Ss Run B)
(Yj3V m0 br initial s t bs pl rows n bo arr tx log builder br0 tr dst src ret Low M At G Bin Tin Sz D S Ds Ss Run Off L)).
Qed.
Theorem Yj3j {F}X m0 br(s t:state 64 F)bs pl rows n bo arr tx log buf addr ret:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M G Addr Fit Query Run Beside.
pose proof Beside as((_&_&_&hp&Hp&_) &_).
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yo in H;rewrite Hp in H;injection H as<-.
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(Cover:forall h xs ys,List.Forall2(YaR en bs)(block_rows++[YaF])xs ->List.Forall2(YaR en tx)tx_rows ys ->YdQ en h(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall x,Ycz addr(record_key_size row)x ->exists b len,
(Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yx q<>Yx item/\YZ q b len) /\YB b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:YdQ en hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh))by(change(YdQ(Yl en)hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaR en bs)(block_rows++[YaF])old)by(change(List.Forall2(YaR(Yl en)bs)(block_rows++[YaF])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaR en tx)tx_rows fresh)by(change(List.Forall2(YaR(Yl en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(Yp3 en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh))(Yx item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
apply(Yj3b X m0 br fin t);[exact Exit|].
exact(Yj3d X m0 br en fin bs pl rows n bo arr tx log buf true row(Yx item)addr(n2w 1)rv ltac:(intros _;discriminate)Low Ge Member Se Me T K V Fit Cover Body(Yj3b X m0 br s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
Theorem Yj3k {F}X m0 br(s t:state 64 F)bs pl rows n bo arr tx log kb:let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->YJr X m0 br s bs pl rows n bo arr tx log kb ->YJr X m0 br t bs pl rows n bo arr tx log kb.
Proof.
intros builder Low M G addr FitKey Addr Run Beside.
pose proof G as(hp&old&fresh&_&_&_&BsFit&TxFit&Bs&Ts&Block&Tx&_&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Ycz addr(record_key_size row)a ->exists b len,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a).
{ intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply QgJ.active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
apply(Yj3b X m0 br fin t);[exact Exit|].
refine(Yj3d X m0 br en fin bs pl rows n bo arr tx log kb false row(Yx item)addr(n2w 1)rv ltac:(intro E9;discriminate E9)Low Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)_ Body(Yj3b X m0 br s en bs pl rows n bo arr tx log kb Entry Beside)).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Theorem Yj3l {F}X m0 br(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log kb rv:let buf:=YE bs in let builder:=BuilderKeyBuffer kb in 88<=w2n bs ->mapped s ->YcM s hp tab segments records zones ->Ya1 s bs pl rows n bo arr tx log builder ->YlB s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YwU segments buf 52 ->YeBw records zones buf 52 ->(forall b k,X b k ->YV b k buf 52) ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->YJr X m0 br s bs pl rows n bo arr tx log kb ->YJr X m0 br t bs pl rows n bo arr tx log kb.
Proof.
intros buf builder Low M Dir G Snapshot Sk Lo End Early Covered Away Apart Run Beside.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yo in H;rewrite P in H;injection H as<-.
destruct(YeDY s t hp tab segments records zones buf rv(fun x stop more=>Ya1 x bs pl rows n bo arr tx log builder/\YJr X m0 br x bs pl rows n bo arr tx log kb)M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj G Beside))as(_&_&_&_&_&_&Out).
- intros x y stop more Grow Data Dom Byte(Gr&Be).
assert(Keep:YdH x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
split;[exact(Y4O x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep)|].
exact(Yj3g X m0 br x y bs pl rows n bo arr tx log kb Lo End Early Apart Gr Gl Dom Byte Keep Be).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y4O s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeC6 s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeDb u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
+exact(proj1(Yd7r u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+refine(Yj3k X m0 br u mid bs pl rows n bo arr tx log kb Low Me Gu Fit Key Mark _).
exact(Yj3g X m0 br s u bs pl rows n bo arr tx log kb Lo End Early Apart G Gl Dom Byte W Beside).
- exact Run.
- exact Out.
Qed.
Theorem Yj3m {F}X m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log buf off:let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial(YNh off)s ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->evaluate(YNh off,s)=(None,t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M At In G Run Beside.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeII off In)as(br0&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br0(block_rows++[YaF]))by(apply in_or_app;auto).
destruct(Ybn s bs _ _ br0 Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybn s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcPd s t off bs tx(Yx source)(Yx target)(YP _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yj en bs(record_offset br0)=Word(Yx target))by(change(Yj(Yl en)bs(record_offset br0)=Word(Yx target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yj en tx(record_offset tr)=Word(Yx source))by(change(Yj(Yl en)tx(record_offset tr)=Word(Yx source));rewrite Entry,To;exact(proj2 SS)).
apply(Yj3b X m0 br end_ t);[exact Exit|].
exact(Yj3i X m0 br initial en end_ bs pl rows n bo arr tx log buf br0 tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src ltac:(rewrite Bo;cbn[List.In]in In;repeat destruct In as[<-|In];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction])Body(Yj3b X m0 br s en bs pl rows n bo arr tx log buf Entry Beside)).
Qed.
End Qcoi.
Module Qcoj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QDP QJR QsV QnK QNl QY1 Qog QVh QY8 Qcy Qai Qan Qcz Qaj QaV Qav QX8 QZq QY9 QeE Qxz QLz Q0T QTq QWW QWK QXn Qjg Qii QdR QbN Qck Qjw QvJ Qah Qa7 QgV Qaui QT7 QHq Qar Qdh Qep Qd8 Qhz QTx QE3 QE2 Q1e QUK Qew Q0S QB8 QyY Q0D QMm Qvj Q0i Q1h QOE Qb9 Qaz QkB QDK QU3 QXK QWo QG8 QaB QsO QdW Qaug Qauh Qasu Qasr Qauj Q7c Qaql QgN Qdc QarV QasA Qasd Qaso QaP QbL Qfl QdA QfX Qao Qcs Qcn Qco Qau QaM QfE Qsh Qax Qeu Qas3 Qasp Qasq QbP Qasl QyJ QaI Qarv Qk4 QlG Qc1 Qast Qbh Ql7 Qbg Qbf Qau8 Qau9 QauA Qev Qi3 QMQ Qiw QauB Qau0 Qjs Qoh QBD Qq7 QkS QZE Qau2 Qau6 Qgs QfD Qha Qg3 QaN QcG Qe6 Qfk Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qf0 QaD Qdy QfV Qh3 Qkn Qj5 QCn Qdd Qig Qauk QsG QXQ Qats QauE Qgn Qgc Qcj QiQ QauC Qfd QPp Q1g Qez Q1k Qaul Qaum Q1l Q1Q Q2p.
Import QgT Qcoi.
Open Scope N_scope.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Lemma Yj3n {F}X m0 br(s:state 64 F)bs pl rows n bo arr tx log buf:YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br(Yl s)bs pl rows n bo arr tx log buf.
Proof. apply Yj3b;destruct s;reflexivity. Qed.
Lemma Yj3o {F}X m0 br(s:state 64 F)bs pl rows n bo arr tx log buf:YJr X m0 br(Yl s)bs pl rows n bo arr tx log buf ->YJr X m0 br s bs pl rows n bo arr tx log buf.
Proof. apply Yj3b;destruct s;reflexivity. Qed.
Theorem Yj3p(X:word 64->N->Prop)m0 br input ctxt s0 k entry s t bs pl rows n bo arr tx log buf addr nib lower rv:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->Ya1 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Ywt s bs pl rows n bo arr tx log builder addr 20 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YJr X m0 br s bs pl rows n bo arr tx log buf ->YJr X m0 br t bs pl rows n bo arr tx log buf.
Proof.
intros builder D start Root At Nib Nlo Floor High G Addr Fit Query U P Run Cut Be.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cs.
assert(Low:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Ypq block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)];[exact(Yj3b X m0 br s t bs pl rows n bo arr tx log buf Fr Be)|].
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Ywt en bs pl rows n bo arr tx log builder addr 20)by(change(Ywt(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeCW en fin bs pl rows n bo arr tx log builder addr(n2w 88)[]val Me Ge ltac:(change(w2n(n2w 88:word 64))with 88;lia)ltac:(change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia)ltac:(intros off tab[])ltac:(intros off tab[])Arg Fit Q Mark)as(New&_).
pose proof(Yj3j X m0 br en fin bs pl rows n bo arr tx log buf addr val Low Me Ge Arg Fit Q Mark(Yj3b X m0 br s en bs pl rows n bo arr tx log buf Eq Be))as Bf.
assert(Gb:Ya1 before bs pl rows n bo arr tx log builder)by(change(Ya1(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib))by(rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaO _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
apply(Yj3b X m0 br last t bs pl rows n bo arr tx log buf Exit).
exact(Yj3e X m0 br input ctxt s0 k before last lower bs pl rows n bo arr tx log buf nib rv D Full Nb Nlo U P Gb Floor High Read Time(Yj3b X m0 br fin before bs pl rows n bo arr tx log buf Back Bf)).
Qed.
Theorem Yj3q(X:word 64->N->Prop)m0 br input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YJr X m0 br u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya1 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl u(w_ts w)pins ->YqP u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcM u hp directory segments records zones ->YlB u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YJr X m0 br z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High Be D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbC=Some(ValWord buf)).
{ rewrite(YeCr body u _ Ce Full),<-(YeCr body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH Ys1 Ybm=true)Hit));exact Nib. }
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
assert(M0:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Full)as AtU.
assert(CutU:lower<=clock z).
{ pose proof(YaO _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia. }
assert(LowBs:w2n YG<=w2n(w_bs w))by lia.
assert(Low88:88<=w2n(w_bs w))by(change(w2n YG)with 2701132496 in LowBs;lia).
refine(Yj3o X m0 br z _ _ _ _ _ _ _ _ _(proj1(YeFB input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor(fun x=>YJr X m0 br x(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf)D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye6d pins Off)G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _(Yj3n X m0 br u _ _ _ _ _ _ _ _ _ Be)_ _ _))).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDN start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- exact CutU.
- intros p x1 y1 Piece Mx Kb Gx Do Ix.
apply Yj3n;apply Yj3o in Ix;exact(Yj3c X m0 br x1 y1 p buf(w_bs w)pl rows n bo arr(w_ts w)(w_log w)Piece Mx Kb ltac:(lia)Hi Gx Do Ix).
- intros x1 y1 addr rv AtX Gx Addr Fit Q Do Ix.
apply Yj3n;apply Yj3o in Ix;refine(Yj3p X m0 br input ctxt s0 k u x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf addr nib lower rv D AtU AtX Ni ltac:(lia)LowBs High Gx Addr Fit Q U P Do _ Ix).
pose proof(YaO _ _ _ _ AtX)as T;rewrite Run,Do in T;cbn[snd]in T;lia.
- intros x1 y1 rv AtX Kb Gx _ Do Ix.
apply Yj3n;apply Yj3o in Ix;refine(Yj3f X m0 br start x1 y1(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf rv M0(Yae _ _ _ D)(Yn _ _ _ _ _ _ AtU AtX)_ ltac:(lia)Hi Align Kb Gx Do Ix).
change(w2n YG)with 2701132496 in LowBs;unfold sourceBase;lia.
Qed.
End Qcoj.
Module Qcok.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE.
Import QXK QdR.
Import QA7 Qf6 QbA Qa3 Qaq QZ Qcm Qbs Qa9 QcK Qbd QwT Qad Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QaV QX8 QZq QY9 Qxz QLz Q0T QTq QXn Qjg Qii QvJ Qah Qa7 QT7 QE2 QHq Q0D QXQ QkB QDK QU3 QWo QaB Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qax Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD Qdc Qdy QfV Qh3 Qkn QfX Qco Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Qq7 QaP.
Import QPp Q1l Q1Q Q2p Q25 Q1k Qez QG8 Qhz Qep.
Open Scope N_scope.
Import QgT QQH Qcoi Qcoj.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Theorem Yj3r {F}X m0 br(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial YhS s ->Ya1 s bs pl rows n bo arr tx log builder ->YKT X s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YhS,s)=(Some(panSem.Return rv),t) ->YJr X m0 br s bs pl rows n bo arr tx log buf ->exists mid,reached YhS s YSA mid/\
evaluate(YSA,mid)=(Some(panSem.Return rv),t) /\
Ya1 mid bs pl rows n bo arr tx log builder/\
YKT X mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\
(YpO s ->YpO mid) /\YJr X m0 br mid bs pl rows n bo arr tx log buf.
Proof.
intros builder Low M Root G C Front Prior R Be.
assert(Start:reached YhS s YhS s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:YpO s ->YpO s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached YhS s(YNh off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yiwl X initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);pose proof(Yj3m X m0 br initial st mid bs pl rows n bo arr tx log buf off Low M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Run Be)as Bn;clear Be;rename Bn into Be;assert(E:YpO s ->YpO mid)by(intro Begin;exact(Yg2P initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhS s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty Be)))))).
Qed.
Theorem Yj3s(X:word 64->N->Prop)m0 br input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower directory floor:
(forall b len,X b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
(forall b len,X b len ->YV b len(YE(w_bs w))52) ->YJr X m0 br en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->YKT X en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya1 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YKT X fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\
YJr X m0 br fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf.
Proof.
intros High AwayKey BeEn D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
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
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
YKT X y bs pl rows n bo arr tx log buf cell directory floor/\YJr X m0 br y bs pl rows n bo arr tx log buf).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Yiwk X en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|exact(Yj3b X m0 br en(Yl en)bs pl rows n bo arr tx log buf(FrameId en)BeEn)]. }
assert(Step:YFD YbB b Q Ydk).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLL Ydk x Q Cx(fun _=>false)account_scan_writer(YeCi _ x Q Cx _)ltac:(intros q X9;discriminate X9)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&BeU0).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(Yiwk X(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&Guard).
assert(BeU:YJr X m0 br u bs pl rows n bo arr tx log buf)by exact(Yj3b X m0 br(Yl u)u bs pl rows n bo arr tx log buf(eq_sym(FrameId u))BeU0).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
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
destruct(YeDv u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
destruct(YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
refine(YeEw start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
assert(BeR:YJr X m0 br result bs pl rows n bo arr tx log buf).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
exact(Yj3l X m0 br u result h directory parts records zones bs pl rows n bo arr tx log buf v ltac:(change(w2n YG)with 2701132496 in Floor;lia)Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)AwayKey Run BeU).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
exact(Yj3q X m0 br input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
High BeU D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
refine(Yj3h X m0 br start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before(Ye6d pins Off)Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _ Guard BeU).
intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split;[|exact(Yj3b X m0 br result(Yl result)bs pl rows n bo arr tx log buf(FrameId result)BeR)].
apply(Yiwk X result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|]. split;[|intros b0 len0 In;refine(YXC h parts records zones more rs zs b0 len0(Guard b0 len0 In)_ Progress);destruct BeU as((_&_&_&hx&Hx&Fx&_) &_);unfold Yo in Hx;rewrite(proj1 Dir)in Hx;injection Hx as<-;exact(proj2(proj2(Fx b0 len0 In)))].
exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkG YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm&BeM).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya1 tail bs pl rows n bo arr tx log builder)by(change(Ya1(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(Yiwk X(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:YpO tail)by(change(YpO(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
assert(BeT:YJr X m0 br tail bs pl rows n bo arr tx log buf)by exact(Yj3b X m0 br(Yl mid)tail bs pl rows n bo arr tx log buf ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))BeM).
destruct(Yj3r X m0 br start tail z bs pl rows n bo arr tx log buf cell directory floor val
Low88 M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun BeT)as(m2&_&Eval2&G2&S2&K2&EI&B2).
pose proof(Ye6Q m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(Ya1(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya1(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(Yiwk X m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- apply(Yj3b X m0 br m2 fin bs pl rows n bo arr tx log buf);[|exact B2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
Qed.
End Qcok.
Module Qcol.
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
Import QarV QNl QasA QdR Qasd Qaso QaP QbL Qfl Qag QdA QfX Qao Qcs Qcn Qco Qau QG QaM Qan QfE Qck Qsh QvJ Qax Qa7 Qeu Qas3 Qasp Qah QbN QE3 QHq Qau0 Qcj Qkt QbP QVh Qar QauU Qig QauW Qep Qauf QauC Qfd Qhz Qdh QkS Qaue QauI QauO QauT Q1f QatE QatF QJR QTx Qb6z QBG QcoX Qpr QapK.
Theorem Yj3t {F}(X:word 64->N->Prop)out(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y10 pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya1 u bs pl rows n bo arr tx log builder ->YqP u bs pl rows n bo arr tx log builder buf segments records zones ->Ywl u tx pins ->YcM u hp directory segments records zones ->YCw X u directory out hp segments records zones ->YlB u hp bs pl rows n bo arr tx log builder segments records zones ->Ycx segments records zones bs 80 ->Ycx segments records zones tx 72 ->Ycx segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Ywt u bs pl rows n bo arr tx log builder key 20) ->exists stop more rs zs,w2n hp<=w2n stop/\Ypc hp segments records zones more rs zs/\
YcM z stop directory more rs zs/\YlB z stop bs pl rows n bo arr tx log builder more rs zs/\
Ya1 z bs pl rows n bo arr tx log builder/\
YqP z bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory z a=memory u a) /\YLj u z bs pl rows n bo arr tx log builder/\
YCw X z directory out stop more rs zs/\
(let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in(forall Y,Yj2m u bs tx owns Y ->Yj2m z bs tx owns Y) /\
forall old fresh,List.Forall2(YaR u bs)(block_rows++[YaF])old ->List.Forall2(YaR u tx)tx_rows fresh ->YdQ u hp owns(old++fresh) ->forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a).
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Store Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YP _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye7V)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QE3.YQo)by(cbn[QE3.YQo map List.In]in*;tauto).
pose proof(Ye9M f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:YjY[]cmd=true/\Yhm cmd=true/\excludes_site Yl1 Ymb cmd=true/\
keeps_key(strlit "bs")Ydm cmd=true/\keeps_key(strlit "ts")YAa cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)
|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yi guestFn_add_code_change)
|lookup_merge_table_body Look(Yi guestFn_add_storage_write)
|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yi guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yhw cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:Ygg u).
{ exists hp;split;[exact H|unfold YtC;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)Base(Yvw start M Base)(cmd,u)
(Yn _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(frame:=Y6r(YeEa bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[Pinned|(q&len&Seg&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Yde u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(Ye6e u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before ltac:(lia)Off(fun off tab I=>proj2(proj1(Pin off tab I)))a Pinned)).
- pose proof(Yde u hp r q len Ready Seg);unfold YB in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeEq en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEr en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeEs en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeEt en u(YP _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yz)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YeEf u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key
Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yi guestFn_bal_ensure_account)x ->YeAk x frame)by(intros x Here;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeE8 false)x ->YeAi x frame)by(intros x Here;apply YeAl;exact(YeEF cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeEN start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeEZ cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(Yezl start en u z cmd hp directory segments records zones rv X out Vbody M Base Root(Yn _ _ _ _ _ _ Bsite At)Store Dir
ltac:(intros key K;destruct(Operand key K)as(Fit&Q);split;[exact(YeC8 u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit])Run)as(top&more&rs&zs&Large&Progress&Final&StoreZ).
pose proof(proj1 Final)as PFinal;unfold Yo in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as<-.
assert(Kept:YlB z stop bs pl rows n bo arr tx log builder more rs zs/\YLj u z bs pl rows n bo arr tx log builder).
{ refine(YeDk u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress(proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys Bv Tv All peer base len a Inside Seg Own.
destruct(Yp3 u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr Bv Tv All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(Ye6L u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+exact(Yar _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run).
+exact(Yar _ _(proj1 message_transaction_pointer)(cmd,u)C Tx _ _ Run).
+intros xs ys Bv Tv All;destruct(Yp3 u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr Bv Tv All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|split;[exact(proj2 Kept)|split;[exact StoreZ|split]]]].
{ intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeDP u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+assert(Key:keeps_key(Yag false)YeEc cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)|lookup_merge_table_body Look(Yi guestFn_add_code_change)|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)];reflexivity. }
rewrite(Yar _ _ vector_index_closed(cmd,u)C Key _ _ Run);exact Name.
+split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
*exact(YeDj u hp r segments records zones more rs zs Ready SeparatedRanges Progress). }
{ intros Y(HoldT&HoldR);split.
+intros h xs ys Ph B' T' Gr' item I b0 n0 Seg;unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeDP u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exact(HoldT hp old fresh H B T Gr item I b0 n0 Seg).
+intros h q Ph Nq Rq b0 n0 Seg;unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as<-.
assert(Nz:FLOOKUP(globals z)(Yag false)=Some(ValWord(Yx r))).
{ assert(Key:keeps_key(Yag false)YeEc cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)|lookup_merge_table_body Look(Yi guestFn_add_code_change)|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)];reflexivity. }
rewrite(Yar _ _ vector_index_closed(cmd,u)C Key _ _ Run);exact Name. }
assert(Rz:YaB z stop r).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YfL u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a S0 Cell;apply Keep;right;right;exists base,len;auto. }
assert(E:q=r).
{ apply(Y6h z stop stop);[exact(YaQ z stop q Rq)|exact(YaQ z stop r Rz)|].
rewrite Nz in Nq;injection Nq as E;symmetry;exact E. }
subst q;exact(HoldR hp r H Name Ready b0 n0 Seg). }
intros xs ys B' T' Gr';destruct(Yp3 u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr B' T' Gr')as(<- & <-);exact Words.
Qed.
End Qcol.
Module Qcom.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbN QU Qck.
Import Parameters.
Import QG QQ Qaa Qae.
Import SourceSemantics.
Import Qab Qaj QaQ QaH.
Import lemmas.
Import Qav QY Qan Qac Qas QaW.
Import alignment.
Import Qbq Qb1.
Import extra.
Import option.
Import Qez Qar.
Import asm.
Import list.
Import alist.
Import Qcz.
Import ffi.
Import QKB Qjw Qdh Qd8 Qcj Qb9 Qfd Qig QDP QeE QNl QWW QWK QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE.
Import QXK QdR.
Import QA7 Qf6 QbA Qa3 Qaq QZ Qcm Qbs Qa9 QcK Qbd QwT Qad Qag Qdu QoX QRX Qb3 Qgr QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QaV QX8 QZq QY9 Qxz QLz Q0T QTq QXn Qjg Qii QvJ Qah Qa7 QT7 QE2 QHq Q0D QXQ QkB QDK QU3 QWo QaB Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qax Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qak Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB QbQ Qd4 Qdn Qbj Qc6 QdQ QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qb7 QeS Qev Qf0 QaD Qdc Qdy QfV Qh3 Qkn QfX Qco Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Qq7 QaP.
Import QPp Q1l Q1Q Q2p Q25 Q1k Qez QG8 Qhz Qep QBG QQH QcoW QcoX Qcol Qcob.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Local Abbreviation YhS:=(Yi guestFn_merge_tx_into_block).
Theorem Yj3u {F}Y pk(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in
mapped initial ->reached QG.entry_call initial(YNh off)s ->88<=w2n bs ->List.In off[24;8;40;16;48] ->Ya1 s bs pl rows n bo arr tx log builder ->Yj31 Y pk s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNh off,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
Yj31 Y pk t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At Low In G Cat Front Prior Run.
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
pose proof(Yj33 Y pk s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&X&Res&Own).
destruct(YeIG initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:Ydo(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybq;right;right;right;right;right;auto).
split;[change(Ya1(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(Yj33 Y pk end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycx parts records zones b n ->Ycx more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Yj34 Y pk en end_ h top directory parts more records zones bs pl rows n bo arr tx log buf X Low Dir Snap Ix Res Own Final Snap' New ltac:(lia)Dom Byte _).
intros X0 _ Be.
exact(YiwD X0 _ initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body Be). }
unfold YRK in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Yj3v {F}Y pk(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in
88<=w2n bs ->mapped initial ->reached QG.entry_call initial YhS s ->Ya1 s bs pl rows n bo arr tx log builder ->Yj31 Y pk s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YhS,s)=(Some(panSem.Return rv),t) ->exists mid,reached YhS s YSA mid/\
evaluate(YSA,mid)=(Some(panSem.Return rv),t) /\
Ya1 mid bs pl rows n bo arr tx log builder/\
Yj31 Y pk mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\
(YpO s ->YpO mid).
Proof.
intros builder Low M Root G C Front Prior R.
assert(Start:reached YhS s YhS s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:YpO s ->YpO s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(YaD p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached YhS s(YNh off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yj3u Y pk initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(Yn _ _ _ _ _ _ Root At)Low ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);assert(E:YpO s ->YpO mid)by(intro Begin;exact(Yg2P initial st mid bs pl rows n bo arr tx log builder cell off
M(Yn _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached YhS s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
Theorem Yj3w(Y:word 64->N->Prop)pk input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Ybm,en)=(None,fin) ->lower<=clock fin ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->Yj31 Y pk en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya1 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Yj31 Y pk fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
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
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
Yj31 Y pk y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(Yj33 Y pk en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YFD YbB b Q Ydk).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(YLL Ydk x Q Cx(fun _=>false)account_scan_writer(YeCi _ x Q Cx _)ltac:(intros q X9;discriminate X9)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(Yj33 Y pk(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&XX&Res&Own).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
YcM result top directory more rs zs/\YlB result top bs pl rows n bo arr tx log builder more rs zs/\
Ya1 result bs pl rows n bo arr tx log builder/\
YqP result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory result a=memory u a) /\YLj u result bs pl rows n bo arr tx log builder/\
exists X1,Yj30 Y result bs pl rows n bo arr tx log buf X1/\YCw X1 result directory pk top more rs zs).
{ destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(FarBs:w2n bs<=w2n arr+128)by lia. destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeDv u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _)))))))).
refine(Yj34 Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _).
intros X0 Far Be0.
exact(YiwB X0 _ u result h directory parts records zones bs pl rows n bo arr tx log buf v Low88
Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)ltac:(intros b7 k7 I7;pose proof(Far b7 k7 I7);unfold YV;lia)Run Be0).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
destruct(YeFE input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _)))))))).
refine(Yj34 Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _).
intros X0 Far Be0.
exact(YiwG X0 _ input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
ltac:(intros b7 k7 I7;pose proof(Far b7 k7 I7);lia)Be0 D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
destruct(Yj3t XX pk start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before(Ye6d pins Off)Names Lookup B Under Run Gu Iu Pu Dir Own Snapshot BlockOwned TxOwned CellOwned)as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&Own1&Held1&_);
[|exists top,more,rs,zs;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _))))))));destruct Res as(R1&R2&R3);exists XX;exact(conj(conj R1(conj(Held1 XX R2)R3))Own1)].
intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y9 All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y9 All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&X1&Res1&Own1).
split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(Yj33 Y pk result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|]. split;[|exists X1;exact(conj Res1 Own1)].
exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(YbkG YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya1 tail bs pl rows n bo arr tx log builder)by(change(Ya1(Yl tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(Yj33 Y pk(Yl mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:YpO tail)by(change(YpO(Yl tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yl tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yj3v Y pk start tail z bs pl rows n bo arr tx log buf cell directory floor val
Low88 M(Yn _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI).
pose proof(Ye6Q m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(Ya1(Yl fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya1(Yl z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(Yj33 Y pk m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yl(Yl fin)=Yl z);rewrite Last;reflexivity.
- change(memory(Yl fin)cell=memory en cell);rewrite Last.
change(memory(Yl z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End Qcom.
Module Qcon.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C QrD Qjs QwC QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg Qm0.
Import QcoS Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe QcoZ Q3c QchM Qcof Qtz Qcnj QBE QchK QUt QU8 Qvv Qvm QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yj3x(P:table_instance->Prop)(l:list table_instance):exists k,(forall q,List.In q k<->List.In q l/\P q) /\
(List.NoDup(map Yx l) ->List.NoDup(map Yx k)).
Proof.
induction l as[|x l(k&Mem&Nd)].
- exists[];split;[intros q;cbn;tauto|intros N;exact N].
- destruct(classic(P x))as[Yes|No].
+exists(x::k);split.
*intros q;cbn[List.In];rewrite Mem;split;[intros[<-|(A&B)];tauto|intros([<-|A] &B);tauto].
*intros N;cbn in N|-*;inversion N as[|? ? Out Rest];subst;constructor;[|exact(Nd Rest)].
intros I;apply Out;apply in_map_iff in I as(q& <- &I);apply in_map,(proj1(Mem q)I).
+exists k;split.
*intros q;cbn[List.In];rewrite Mem;split;[tauto|intros([<-|A] &B);[contradiction|tauto]].
*intros N;cbn in N;inversion N;subst;auto.
Qed.
Definition Yj3y {F}(z:state 64 F)h bs q:=Yau q=32/\YaB z h q/\Yzz z bs(Yx q).
 
Lemma Yj3z {F}(z:state 64 F)h bs later rows peers kept:
(forall q,List.In q kept<->List.In q peers/\Yj3y z h bs q) ->YtO z h bs later rows peers ->YtO z h bs later rows kept.
Proof.
intros Mem P bw C;destruct(P bw C)as((nodes&next&Sn&Sx&T) &L);split;[|exact L].
exists nodes,next;split;[exact Sn|split;[exact Sx|]].
intros i v R L1 L2;destruct(T i v R L1 L2)as((q&I&A&W&Rd) &Lt);split;[|exact Lt].
exists q;split;[|exact(conj A(conj W Rd))].
apply Mem;split;[exact I|split;[exact W|split;[exact Rd|]]].
rewrite A;exists bw,nodes,next,i;exact(conj C(conj Sn(conj Sx(conj R(conj L1 L2))))).
Qed.
Lemma Yj40 {F}(z:state 64 F)h bs later rows peers more:YtO z h bs later rows peers ->YtO z h bs later rows(more++peers).
Proof.
intros P bw C;destruct(P bw C)as((nodes&next&Sn&Sx&T) &L);split;[|exact L].
exists nodes,next;split;[exact Sn|split;[exact Sx|]].
intros i v R L1 L2;destruct(T i v R L1 L2)as((q&I&Rest) &Lt);split;[|exact Lt].
exists q;split;[apply in_or_app;right;exact I|exact Rest].
Qed.
Lemma Yj41 {F}(z:state 64 F)h bs later rows peers v:YtO z h bs later rows peers ->Yzz z bs v ->YHN z h peers v.
Proof.
intros P(tab&nodes&next&i&C&Sn&Sx&R&L1&L2).
destruct(P tab C)as((n1&x1&N1&X1&T) &_).
pose proof(proj2 N1)as A1;rewrite(proj2 Sn)in A1;injection A1 as A1;subst n1.
pose proof(proj2 X1)as A2;rewrite(proj2 Sx)in A2;injection A2 as A2;subst x1.
exact(proj1(T i v R L1 L2)).
Qed.
 
Theorem Yj42 input ctxt s0 kk u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock kk s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->YbR v bo arr pl rows n bs cell ->Yj2O start u bo arr pl rows n bs cell ->(forall hp,Yo u hp ->aligned 3 hp ->YQ9 u bs arr) ->YQ9 v bs arr.
Proof.
intros D start U P At Run Cut Pl Sp Fit Nib NL SpPl NibPl BsKey CatV(Cat&Cache&Link&Seed&BufO)Arch.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ At)as Cu.
destruct(Yj2z input ctxt s0 kk u v lower bo arr pl rows n bs cell nibu
D U P At Run Cut Pl Sp Fit Nib NL SpPl NibPl BsKey Cat Cache Link Seed(fun buf Name=>Yj2N u bs buf(Yj2M u bo arr pl rows n bs cell buf BsKey Cat Name)(BufO buf Name)))as(en&fin&idx&w&buf&pins&dir1&floor&Edge&Merge&Frame&Time&Bs&Ready&CacheR&KeyU&Back&Within&KeyW&Ptr&AlU&DomE&ByteE&KeysE&BlockE&Six&Any).
assert(Body:exists body,reached QG.entry_call start(Yi guestFn_process_withdrawals)body/\
reached(Yi guestFn_process_withdrawals)body Ybm en).
{ destruct(Yj2R u en Cu Edge)as(body&A&B);exists body;split;[exact(Yn _ _ _ _ _ _ At A)|exact B]. }
destruct Body as(body&Root&Inn).
destruct(Yj2K input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir1 floor
D Root Inn Sp ltac:(rewrite Bs;exact Fit)NL U P Merge Time Ready CacheR)as(world&item&LiveEn&LiveF&CacheF&Gf&GuardC&BeC).
pose proof Ready as(Wt&Geo&Active&Pin&Off&Scan&NibE&NibF&SpF&CacheE&LinkE).
pose proof Geo as[Gk _ KeyArr BufArr BufAl BufTx FloorArr].
pose proof Wt as(hw&aw&dw&ew&_&_&_&_&_&_&_&_&_&KeyLog&LogBo&BoArr&ArrTx&_).
rewrite KeyW in KeyLog.
pose proof CacheR as(WithinE&_&Fields&_).
rewrite Bs in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*.
assert(Sb:128<=w2n YG)by(vm_compute;discriminate).
assert(Bs88:128<=w2n bs)by lia.
 
destruct(Arch _ Ptr AlU)as(ws&item0&buf0&last&hp&dir&origin&packet&registry&regions&records&zones&X&Live&KeyA&Header&Saved&Facts&Clear&Regy).
assert(buf0=buf)by(change(FLOOKUP(globals u)YbC=Some(ValWord buf))in KeyU;rewrite KeyU in KeyA;now injection KeyA);subst buf0.
destruct(live_cache_unique u ws item0 world item Live(Back world item LiveEn))as(<- & <-).
specialize(Clear tx Ptr).
destruct Regy as(z&h&rowsz&peers0&own&oldTx&Top&Prefix&Extra&InnersZ&Grow&DomZ&ByteZ&Slots&KeptZ&Each).
specialize(Grow tx Ptr).
destruct(Yj3x(Yj3y z h bs)peers0)as(peers&Mem&NdM).
set(PP:=Yyg last hp dir registry regions X packet)in*.
pose proof(Yj2w u bs arr tx buf item0 last hp dir origin packet registry regions records zones X Ptr Saved Facts Clear
z h rowsz peers0 own oldTx Top Grow DomZ ByteZ Slots KeptZ)as ClearP.
destruct(Yj2x u bs arr tx buf item0 last hp dir origin packet registry regions records zones X Ptr Header Saved Facts
z h rowsz peers0 own oldTx Top Grow DomZ ByteZ Slots KeptZ Each)as(st&NameS&WidthS&ReadyS&TargetS&StX&ClearQ&SeedQ&TarP).
set(Q:=Y3F z h bs peers0 st)in*.
assert(Kc:Yj3H u en bs log tx)by exact Any.
pose proof(merge_entry_above u en bs arr log tx ltac:(lia)ltac:(lia)Kc)as Kept.
destruct(Yj3M u en bo arr pl rows n bs cell tx log buf dir1 floor item0 last hp dir origin packet registry regions records zones X z h peers0 st
Cat Ptr Kept DomE ByteE KeysE Active Scan Fields Bs88 Within Saved Facts ClearP ClearQ StX SeedQ TarP)as(Ed&BeQ&GuardQ&Reg0).
subst dir1.
set(Y:=fun b k=>X b k \/YnX z h bs peers0 b k)in*.
pose proof Top as(Hz&_&_&_&_&RowsZ&_&ReadyZ& (GrpZ&PairZ) &NdZ&GapZ&BoundZ&_).
pose proof Active as(te&olde&freshe&Hte&Ale&Hie&BsT&TxT&_&_&Be&Te&Nde&Gre&Boundse).
assert(MarkE:mapped en).
{ refine(path_mapped _ _ _ _ _(Yn _ _ _ _ _ _ Root Inn)).
split;[exact Cs|exact(YR guestAst _ s0 D)]. }
 
destruct(row_member z bs _ rowsz outer_row RowsZ Yj3R)as(br&BrIn&BrRep).
assert(BrZ:YaB z h br)by exact(ReadyZ br BrIn).
assert(BrU:YaB u tx br).
{ refine(Yst z u h tx br BrZ Grow DomZ ByteZ _).
intros c l a J Ca;exact(KeptZ br(in_or_app _ _ _(or_introl BrIn))BrZ c l a J Ca). }
assert(BrRu:YaR u bs outer_row br).
{ destruct BrRep as((Dz&Cz) &Rest);split;[split;[rewrite DomZ;exact Dz|]|exact Rest].
change(Yj u bs 32=Word(Yx br));rewrite Slots by(left;lia);exact Cz. }
assert(OutRow:List.In outer_row block_rows)by(unfold outer_row,block_rows;cbn[List.In];tauto).
pose proof(Six outer_row br OutRow BrRu BrU)as BrWords.
assert(OutE:Yj3Q(memory u)br en bs).
{ exists te;split;[exact Hte|split;[|split;[|exact BrWords]]].
- destruct BrRu as((Du&Cu0) &_);split;[rewrite DomE;exact Du|].
change(Yj en bs 32=Word(Yx br));rewrite<-Cu0;unfold Yj;apply BlockE;rewrite Yq by(pose proof(w2n_lt tx);change(record_offset outer_row)with 32;lia);change(record_offset outer_row)with 32;lia.
- refine(Yst u en tx te br BrU ltac:(lia)DomE ByteE _);intros c l a J Ca;exact(BrWords c l a J Ca). }
assert(LowQ:forall b k,Q b k ->w2n arr+128<=w2n b)by(intros b k J;exact(proj1(proj1 ClearQ b k J))).
destruct(Yj3s Q(memory u)br input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir floor
ltac:(intros b k J;pose proof(LowQ b k J);lia)ltac:(intros b k J;pose proof(LowQ b k J);rewrite Bs;unfold YV;lia)ltac:(rewrite Bs;exact(conj BeQ OutE))D Root Inn Wt Gk BufArr BufAl BufTx Sp ltac:(rewrite Bs;exact Fit)NibE NL Off U P Merge Time
ltac:(rewrite Bs;exact Active)Pin ltac:(rewrite Bs;exact GuardQ)NibF SpF)as(_&GuardF&_&BeF&OutF).
destruct(Yj3w Y packet input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir floor
D Root Inn Wt Gk BufArr BufAl BufTx Sp ltac:(rewrite Bs;exact Fit)NibE NL Off U P Merge Time
ltac:(rewrite Bs;exact Active)Pin ltac:(rewrite Bs;exact Reg0)NibF SpF)as(_&RegF&_).
 
assert(OffK:w2n(YE bs+n2w 52)%w=w2n(YE bs)+52)by(apply Yq;pose proof(w2n_lt arr);lia).
assert(JbPos:0<YJ)by(vm_compute;reflexivity).
assert(FitG:forall b k,Yj3O bs arr b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n te)by(intros b k(-> & ->);rewrite OffK;lia).
assert(GapU:forall row r,List.In row(block_rows++[YaF]) ->YaR u bs row r ->YaB u tx r ->Yaw(YCl bs arr)r).
{ intros row r I Rep Rr;apply GapZ,in_or_app;left.
exact(rows_u u bs arr tx z h rowsz peers0 own oldTx Top Grow DomZ ByteZ Slots KeptZ row r I Rep Rr). }
pose proof(Yj3J u en bs arr log tx pl rows n bo _ BsKey KeyLog LogBo BoArr ArrTx Kc Active GapU te olde Hte Be(fun r I=>proj1(proj1 Gre r(in_or_app _ _ _(or_introl I)))))as GapE.
assert(BeG:YsW(Yj3O bs arr)(memory en)en bs pl rows n bo arr tx log buf).
{ refine(Yj35 _(memory en)en te bs pl rows n bo arr tx log buf olde freshe Hte(fun _ _ _ _ _=>eq_refl)FitG _ ltac:(lia)Be Te Gre _ _ _).
- intros b k(-> & ->);left;rewrite OffK;lia.
- intros r I b k c l(-> & ->)Seg;unfold YV;rewrite OffK;apply in_app_or in I as[I|I].
+pose proof(GapE r I _ _ c l(conj eq_refl eq_refl)Seg)as A;unfold YV,Yc6 in A;lia.
+destruct(Yiwv en tx tx_rows freshe r Te I)as(row&Ir& (_&Cr) &_).
pose proof(Fields _ _ Ir Cr);pose proof(proj1(Yde en te r c l(proj1(proj1 Gre r(in_or_app _ _ _(or_intror I))))Seg));lia.
- destruct Scan as(_&ps&rs&zs&_&_&Index&_).
exact(YeDl en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ps rs zs Index).
- intros r N1 R1 b k c l(-> & ->)Seg;unfold YV;rewrite OffK.
destruct Scan as(_&ps&rs&zs&_&_&Index&_).
destruct(Index te olde freshe Hte Be Te Gre)as(r2&N2&_&L2&R2&_).
rewrite N1 in N2;injection N2 as N2.
rewrite<-(Ya8 en te te r r2(YaQ _ _ _ R1)(YaQ _ _ _ R2)N2)in L2.
pose proof(proj1(Yde en te r c l R1 Seg));lia. }
assert(GuardG:YKT(Yj3O bs arr)en bs pl rows n bo arr tx log buf cell dir floor).
{ refine(Yiws _(YhZ en)en _ _ _ _ _ _ _ _ _ _ _ _ te Hte FitG _ WithinE).
intros b k(-> & ->);left;rewrite OffK;lia. }
destruct(Yiwn(Yj3O bs arr)(memory en)input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir floor
ltac:(intros b k(-> & ->);rewrite OffK;lia)ltac:(intros b k(-> & ->);rewrite Bs;unfold YV;rewrite OffK;lia)ltac:(rewrite Bs;exact BeG)D Root Inn Wt Gk BufArr BufAl BufTx Sp ltac:(rewrite Bs;exact Fit)NibE NL Off U P Merge Time
ltac:(rewrite Bs;exact Active)Pin ltac:(rewrite Bs;exact GuardG)NibF SpF)as(_&_&_&BeGf).
rewrite Bs in GuardF,BeF,OutF,RegF,BeGf;fold tx log in GuardF,BeF,RegF,BeGf.
 
pose proof Gf as(top&old&fresh&Ht&Al&Cap&_&Room&BsF&TsF&RowsF&FreshF&NdF&GrpF&BoundsF).
destruct(evaluate_invariants _ _ _ _ Merge)as(DomF&_&ByteF&_).
assert(KeyF:FLOOKUP(globals fin)YbC=Some(ValWord buf)).
{ rewrite<-Gk;exact(Yar _ _(proj1 builder_key_checks)(Ybm,en)(proj1 MarkE)
(eq_refl:keeps_key YbC Yhr Ybm=true)_ _ Merge). }
assert(NameF:FLOOKUP(globals fin)(Yag true)=Some(ValWord(Yx st))).
{ rewrite<-NameS,<-(KeysE(Yag true)ltac:(cbn[List.In];tauto)).
refine(Yar(Yag true)Yhr _(Ybm,en)(proj1 MarkE)_ _ _ Merge);vm_compute;reflexivity. }
pose proof(proj1 BeF)as WordsF.
assert(StF:YaB fin top st).
{ refine(Yst u fin tx top st ReadyS ltac:(lia)ltac:(rewrite DomF;exact DomE)ltac:(rewrite ByteF;exact ByteE)_).
intros c l a J Ca;exact(WordsF c l a(or_intror J)Ca). }
assert(TarW:forall q,List.In q peers ->forall c l,YZ q c l ->YnX z h bs peers0 c l).
{ intros q I c l Seg;apply Mem in I as(I&W&R&T);exists q;exact(conj I(conj W(conj R(conj T Seg)))). }
assert(TarKept:forall q,List.In q peers ->Yb9(YZ q)z fin).
{ intros q I c l a Seg Ca;rewrite(WordsF c l a(or_introl(TarW q I c l Seg))Ca).
apply Mem in I as(I&W&R&T);exact(KeptZ q(in_or_app _ _ _(or_intror I))R c l a Seg Ca). }
assert(DomZF:memaddrs fin=memaddrs z)by(rewrite DomF,DomE;exact DomZ).
assert(ByteZF:be fin=be z)by(rewrite ByteF,ByteE;exact ByteZ).
destruct OutF as(t1&H1&SlotF&BrF&BrWf).
assert(t1=top)by(unfold Yo in H1,Ht;rewrite Ht in H1;now injection H1);subst t1.
assert(SlotZ:Yj z bs 32=Word(Yx br))by exact(proj2(proj1 BrRep)).
assert(InnersF:forall later:word 64,w2n h<=w2n later ->YtO fin top bs later old peers).
{ intros later Le.
refine(YiPw z fin h top bs later rowsz peers old peers br(Yj3z z h bs later rowsz peers0 peers Mem(InnersZ later Le))SlotZ(eq_trans(proj2 SlotF)(eq_sym SlotZ))BrIn BrZ _ ltac:(lia)DomZF ByteZF _ _).
- intros r I E;refine(Ya8 fin top top r br(YaQ _ _ _(proj1(proj1 GrpF r(in_or_app _ _ _(or_introl I)))))(YaQ _ _ _ BrF)E).
- intros c l a J Ca;rewrite(BrWf c l a J Ca);exact(KeptZ br(in_or_app _ _ _(or_introl BrIn))BrZ c l a J Ca).
- intros r I _ _ _;exact(conj I(TarKept r I)). }
assert(FreshQ:forall r,List.In r fresh ->Yaw Q r).
{ destruct BeF as(_&_&_&h2&H2&_&o1&f1&B1&T1&G1&Sep).
destruct(Yp3 fin top h2 bs tx _ _ old fresh o1 f1 _ _ RowsF FreshF GrpF B1 T1 G1)as(<- & <-).
intros r I;exact(YRu Q r(Sep r(in_or_app _ _ _(or_intror I)))). }
pose proof Saved as(ws1&pl1&msg1&_&_&_&DataL&_).
assert(DataF:Yg9 fin ws bs(n2w 88)msg1 Y item0).
{ pose proof LiveF as(h3&H3&_&_&WsLow& (Nw&Sw&Wi&Ro&Ri)).
destruct CacheF as(h4&w4&i4&_&_& (Nw4&_) &Pl4&_).
rewrite Nw in Nw4;injection Nw4 as<-.
destruct DataL as(_&_&_&_&_&_&Loc&High).
unfold sourceBase in WsLow.
refine(conj _(conj Pl4(conj Sw(conj Wi(conj Ro(conj(ex_intro _ h3 Ri)(conj _ _))))))).
- change(w2n(n2w 88:word 64))with 88;lia.
- intros c l Seg;destruct(Loc c l Seg)as[(_&B)|B];[left|right;exact B].
change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Yde fin h3 item0 c l Ri Seg));split;[lia|exact B].
- intros c l J;left;exact(High c l J). }
assert(HeaderF:YFj fin bs).
{ destruct Header as(ix&N1&Rd1&Ap).
exists st;split;[exact NameF|split;[exact(YqV fin top st(YaQ _ _ _ StF))|]].
rewrite NameS in N1;injection N1 as N1.
assert(ix=st)by(rewrite<-Rd1,<-N1;exact(YqV u tx st(YaQ _ _ _ ReadyS))).
subst ix;intros w1 q L1;destruct(live_cache_unique fin ws item0 w1 q LiveF L1)as(<- & <-);exact(Ap ws item0 Live). }
assert(ArchF:YQ9 fin bs arr).
{ refine(Yj3P fin bs pl rows n bo arr tx log buf cell dir floor packet top ws(n2w 88)msg1 item0 st old fresh peers Y Q(memory u)(memory en)(memory en)Ht Al Cap Room BsF TsF RowsF FreshF NdF GrpF BoundsF ltac:(lia)BsKey ltac:(lia)BoArr BufArr BufTx
RegF GuardF BeF(proj1 BeC)BeGf LiveF DataF HeaderF KeyF NameF WidthS StF _ _ _ _ _ _ _).
- refine(LowQ(Yx st)88(or_intror _));left;split;reflexivity.
- intros c l J;exact(conj(or_introl(StX c l J))(or_intror J)).
- apply NdM;rewrite List.map_app in NdZ;exact(List.NoDup_app_remove_l _ _ NdZ).
- intros q I;pose proof I as I0;apply Mem in I as(I&W&R&T).
destruct(Each q I W R T)as(E1&E2&E3).
assert(Iz:List.In q(rowsz++peers0))by(apply in_or_app;right;exact I).
split;[|split;[|split]].
+refine(Yst z fin h top q R ltac:(lia)DomZF ByteZF _);exact(TarKept q I0).
+exact(E3 tx st Ptr NameS ReadyS).
+intros b k c l J Seg;exact(proj2(GrpZ q Iz)b k c l(Extra b k J)Seg).
+intros c l Seg;destruct(E1 c l Seg)as(A1&A2&_);pose proof(proj2(Yde z h q c l R Seg)).
split;[exact A1|split;[exact A2|split;[lia|]]].
exact(conj(or_intror(TarW q I0 c l Seg))(or_introl(TarW q I0 c l Seg))).
- intros q r I J Ne;apply Mem in I as(I&_);apply Mem in J as(J&_).
exact(PairZ q r(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_intror J))Ne).
- intros later Le;apply Yj40,InnersF;lia.
- intros q I W T;destruct(Yj41 fin top bs top old peers _(InnersF top ltac:(lia))T)as(q0&J&E&_).
pose proof(FreshQ q I _ _ _ _(or_introl(TarW q0 J _ _(or_introl(conj eq_refl eq_refl))))(or_introl(conj eq_refl eq_refl)))as A.
rewrite E in A;unfold YV in A;lia. }
pose proof(path_mapped _ _ _ _(conj Cs(YR guestAst _ s0 D))At)as Mu.
assert(Mf:mapped fin)by exact(YQ _ _ _ _ Merge MarkE).
assert(Hv:Yo v top)by(change(Yo(Yl v)top);rewrite Frame;exact Ht).
refine(Yj2e start fin v bo arr pl rows n bs cell top top Mf Ht Hv(conj(N.le_refl _)Cap)Al BsKey ltac:(lia)
(f_equal(fun s=>memaddrs s)Frame)(f_equal(fun s=>be s)Frame)(fun a _ _ _=>f_equal(fun s=>memory s a)Frame)
(fun key _=>f_equal(fun s=>FLOOKUP(globals s)key)Frame)_ CacheF ArchF).
exact(YyU v fin bo arr pl rows n bs cell(YQ _ _ _ _ Run Mu)(eq_sym Frame)CatV).
Qed.
End Qcon.
Module Qcoo.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qae Qad Qbb Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe Qaq QBD Q1K Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB Qhz QatX Qca Qol Qcq Qato.
Open Scope N_scope.
 
Local Definition low_region(parts:word 64->N->Prop)stop(b:word 64)(len:N):=parts b len \/(b=n2w 88/\len=stop-88).
Lemma Yj43 {F}(s:state 64 F)stop tab ks ns ord pos size stride cap:88<=stop ->stop<=w2n tab ->YdI s tab ks ns ord pos size stride cap ->YnJ(n2w 88) (stop-88)tab ks ns ord cap stride.
Proof.
intros Low High((Tn&No&_) &Tk&Kn&_).
assert(E:w2n(n2w 88:word 64)=88)by reflexivity.
unfold YnJ,YV;rewrite E;repeat split;left;lia.
Qed.
Lemma Yj44 {F}(s:state 64 F)hp tab parts records zones stop:112<=stop ->stop<=w2n tab ->stop<=w2n hp ->YcM s hp tab parts records zones ->YcM s hp tab(low_region parts stop)records zones.
Proof.
intros Low High Top(H&Name&Floor&Bounds&Index&Cat).
assert(E:w2n(n2w 88:word 64)=88)by reflexivity.
split;[exact H|split;[exact Name|split;[exact Floor|split;[|split]]]].
- intros b len[P|(-> & ->)];[exact(Bounds b len P)|rewrite E;lia].
- destruct Index as[(ks&ns&ord&half&Lay&Node&Empty&Half&A1&A2&A3&End&Sep)|(Table&Values)].
+left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Node|split;[exact Empty|split;[exact Half|split;[exact A1|split;[exact A2|split;[exact A3|split;[exact End|]]]]]]]].
intros b len[P|(-> & ->)];[exact(Sep b len P)|exact(Yj43 s stop tab ks ns ord _ _ _ _ ltac:(lia)High Lay)].
+right;split.
*destruct Table as(ks&ns&ord&half&pos&next&Sep&Ready&Rest).
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Rest)].
pose proof(proj1(proj1 Ready))as Lay.
intros b len[P|(-> & ->)];[exact(Sep b len P)|exact(Yj43 s stop tab ks ns ord _ _ _ _ ltac:(lia)High Lay)].
*refine(Ybme s tab _ _ _ _ Values).
intros ptr Known u Same;exact(Known u(fun b len a P Cell=>Same b len a(or_introl P)Cell)).
- destruct Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Inc:forall p n,YwU parts p n ->YwU(low_region parts stop)p n)by(intros p n(q&len&Q&L);exists q,len;split;[left;exact Q|exact L]).
constructor;try assumption.
+intros ad A;exact(Inc _ _(Rows ad A)).
+intros ad k b len A Z;exact(Inc _ _(Cover ad k b len A Z)).
Qed.
 
Theorem Yj45 {F}(s:state 64 F)bo arr pl rows n bs cell other:88<=w2n other ->w2n other+8<=w2n arr+128 ->YbR s bo arr pl rows n bs cell ->YbR s bo arr pl rows n bs other.
Proof.
intros Low High(Pay&Journal&Tables&hp&dir&parts&records&zones&kb&floor&Dir&Views&Above& (Arr&Top) &Name&Key&Rb&_&Rk&Rs).
assert(Room:88<=w2n arr).
{ destruct Journal as(idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&BoArr&_);lia. }
assert(Inc:forall p k,YwU parts p k ->YwU(low_region parts(w2n arr+128))p k)by(intros p k(q&len&Q&L);exists q,len;split;[left;exact Q|exact L]).
assert(Reg:forall p k,Ycx parts records zones p k ->Ycx(low_region parts(w2n arr+128))records zones p k)by(intros p k(C&Out);exact(conj(Inc p k C)Out)).
split;[exact Pay|split;[exact Journal|split;[exact Tables|]]].
exists hp,dir,(low_region parts(w2n arr+128)),records,zones,kb,floor.
split;[exact(Yj44 s hp dir parts records zones(w2n arr+128)ltac:(lia)ltac:(pose proof(proj1 Above);lia)ltac:(lia)Dir)|].
split.
{ destruct Views as(Block&Ix);split.
- intros items Rep Ready r In b len Sg;destruct(Block items Rep Ready r In b len Sg)as(C&Out);exact(conj(Inc b len C)Out).
- intros r G Ready b len Sg;destruct(Ix r G Ready b len Sg)as(C&Out);exact(conj(Inc b len C)Out). }
split;[exact Above|split;[exact(conj Arr Top)|split;[exact Name|split;[exact Key|]]]].
split;[exact(Reg _ _ Rb)|split;[|split;[exact(Reg _ _ Rk)|exact(Reg _ _ Rs)]]].
destruct Above as(_&Recs&Zones).
assert(E:w2n(n2w 88:word 64)=88)by reflexivity.
split;[exists(n2w 88),(w2n arr+128-88);split;[right;split;reflexivity|rewrite E;lia]|].
split;[intros ad A;specialize(Recs ad A)|intros ad k p len A Z;specialize(Zones ad k p len A Z)];right;lia.
Qed.
End Qcoo.
Module Qtt.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QJi Qax Qa7 QbA Qcm Qbs Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C QrD Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe QcoZ Q3c QchM Qcof Qcnj QchK QUt QU8 Qvv Qvm QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qtz QS3 QBE Qq2 Qb2 QqW Qjg QdD Qcz QuA Qcoo.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition Yj46(s:S)(bs arr:word 64):=forall hp,Yo s hp ->aligned 3 hp ->YQ9 s bs arr.
 
Definition Yj47(start s:S)(pl bs:word 64):=forall b key p,reached QG.entry_call start YaV b ->List.In key Yt8 ->FLOOKUP(globals b)key=Some(ValWord p) ->YdN start p ->w2n p+16<=w2n pl ->w2n p+24<=w2n bs ->memory s p=memory b p.
 
Definition Y2I(start sys fin:S)(pl bs:word 64):=forall b key p,reached QG.entry_call start YaV b ->List.In key Yt8 ->FLOOKUP(globals b)key=Some(ValWord p) ->YdN start p ->w2n p+16<=w2n pl ->w2n p+24<=w2n bs ->memory fin p=memory sys p.
 
Definition YoA(start s:S)bo arr pl rows n bs cell:=Yj2O start s bo arr pl rows n bs cell/\Yj46 s bs arr/\Yj47 start s pl bs.
Theorem Yj48(start s t:S)bo arr pl rows n bs cell hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->(aligned 3 top ->aligned 3 hp) ->w2n bs+80<=w2n(YE bs) ->memaddrs t=memaddrs s ->be t=be s ->Y62 s t hp bs ->
(forall k,List.In k(strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YoA start s bo arr pl rows n bs cell ->YoA start t bo arr pl rows n bs cell.
Proof.
intros M H T Span Al KeyLo Dom Byte Keep Keys(Base&Arch&Addr).
assert(Low:88<=w2n YG)by(vm_compute;discriminate).
assert(BsHp:w2n bs<=w2n hp).
{ pose proof Base as((_&_&_&h&directory&parts&records&zones&keybuf&floor& (Hh&_) &_&_& (ArrLow&Top2) &_&KeyEnd&_) &_).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;lia. }
split;[|split].
- refine(Yj2T start s t bo arr pl rows n bs cell hp top M H T Span Al KeyLo Dom Byte Keep _ Base).
intros key[<-|I];apply Keys;[left;reflexivity|right;right;exact I].
- intros q Q AlQ;unfold Yo in Q,T;rewrite T in Q;injection Q as<-;change(Yo t top)in T.
pose proof Base as(Cat&Cache&_).
pose proof Cat as(_&_&_&h&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
refine(Yj2e start s t bo arr pl rows n bs cell hp top M H T Span AlQ KeyLo ltac:(lia)Dom Byte _ Keys Cat Cache(Arch hp H(Al AlQ))).
intros a L E W;apply(Keep a L E);destruct W as[W|[(W&_)|W]];[left;exact W|right;exact W|right;lia].
- intros b key p Rb In Bind Spot Pl Fit.
refine(eq_trans(Keep p ltac:(pose proof(proj1 Spot);lia)ltac:(lia)ltac:(left;lia))(Addr b key p Rb In Bind Spot Pl Fit)).
Qed.
Theorem Yj49 input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaH=Some(ValWord nibu) ->FLOOKUP(globals(YcC start))YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->YbR u bo arr pl rows n bs(pl+n2w 48)%w ->YbR u bo arr pl rows n bs(pl+n2w 56)%w ->YoA start u bo arr pl rows n bs cell ->YoA start v bo arr pl rows n bs cell/\Yj v bo 64=Yj u bo 64/\memory v cell=memory u cell.
Proof.
intros D start U P At Run Cut Pl Sp Fit Nib Origin NL SpPl NibPl Key P48 P56(Base&Arch&Addr).
destruct(Yj2S input ctxt s0 k u v lower bo arr pl rows n bs cell nibu
D U P At Run Cut Pl Sp Fit Nib NL SpPl NibPl Key P48 P56 Base)as(BaseV&Rest).
split;[|exact Rest].
split;[exact BaseV|split].
2:{ intros b key p Rb In Bind Spot PlRoom Room.
assert(Low:88<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1 Spot)as SpP.
assert(BsArr:w2n bs+8<=w2n arr+128).
{ pose proof(proj1 Base)as(_&_&_&h&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_);lia. }
assert(BaseP:Yj2O start u bo arr pl rows n bs p).
{ split;[exact(Yj45 u bo arr pl rows n bs cell p ltac:(lia)ltac:(lia)(proj1 Base))|exact(proj2 Base)]. }
destruct(Yj2S input ctxt s0 k u v lower bo arr pl rows n bs p nibu
D U P At Run Cut Pl SpP ltac:(lia)Nib(proj1(proj2 Spot)nibu Origin)SpPl NibPl Key P48 P56 BaseP)as(_&_&Same).
exact(eq_trans Same(Addr b key p Rb In Bind Spot PlRoom Room)). }
intros hp _ _.
exact(Yj42 input ctxt s0 k u v lower bo arr pl rows n bs cell nibu
D U P At Run Cut Pl Sp Fit Nib NL SpPl NibPl Key(proj1 BaseV)Base Arch).
Qed.
End Qtt.
Module Qcop.
Import Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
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
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Definition Yj4A(sys:S)bs arr:=exists before mark packet h,reached body sys Yfb before/\Ya before(strlit "out")packet/\
evaluate(Ybm,before)=(None,mark) /\Yo mark h/\
forall t:S,(exists top,Yo t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yz) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)YbC=FLOOKUP(globals mark)YbC ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->YQ9 t bs arr.
Lemma Yj4B:keeps_key(strlit "ws")Ynm YoN=true/\
keeps_key(strlit "bal_accounts")Yhr YoN=true/\
keeps_key YbC Yhr YoN=true/\
forall flag,keeps_key(Yag flag)Yhr YoN=true.
Proof. repeat split;try(intros[]);vm_compute;reflexivity. Qed.
Theorem Yj4C(start sys fin:S)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YPR sys fin rv bs pl rows n bo arr cell ->Yj4A sys bs arr ->YQ9 fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&h&Ru&Out&Ev&Hv&Refresh).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YGo sys u before(YP _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoN mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhL _ _ _ _ Inc);exact Packet).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Site.
pose proof Gr as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_).
assert(Valid:YtC hp).
{ unfold YtC;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRa start mark last lower packet hp rv M Base U P Site OutM H Valid Mark ltac:(lia))as(top&Top&AlTop&Span&Dom&Byte&_&Write).
assert(hp=h)by(unfold Yo in H,Hv;rewrite H in Hv;now injection Hv);subst hp.
pose proof(YP _ _(proj1 M)_ _ Site)as Code.
destruct Yj4B as(Cws&Cba&Cbk&Cix).
assert(G:globals fin=globals last)by exact(f_equal(@globals 64 HostMemory.HostMemory)RetFrame).
apply Refresh.
- exists top;split;[change(Yo(Yl fin)top);rewrite RetFrame;exact Top|split;[exact AlTop|exact Span]].
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)RetFrame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)RetFrame)Byte).
- rewrite G;exact(Yar _ _(proj1 decoder_keeps_ws)(YoN,mark)Code Cws _ _ Mark).
- rewrite G;exact(Yar _ _(proj1 accounts_key_preserved)(YoN,mark)Code Cba _ _ Mark).
- intros flag;rewrite G;exact(Yar _ _(YVe flag)(YoN,mark)Code(Cix flag)_ _ Mark).
- rewrite G;exact(Yar _ _(proj1 builder_key_checks)(YoN,mark)Code Cbk _ _ Mark).
- intros a Small Ne;exact(eq_trans(f_equal(fun u=>memory u a)RetFrame)(Write a Small Ne)).
Qed.
End Qcop.
Module Q1C.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QND Qce3 QnM QLD Qnp QeE QZ3 QaK QaF Qqw QcoR Qtt Qcop.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem Yj4D input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgR pl bo a ->memory t a=memory s a) ->YPR sys fin rv bs pl rows n bo arr cell ->Yj2Y start sys bs arr ->YcG fin bs ->YbR sys bo arr pl rows n bs cell ->Yj4A sys bs arr ->Y2I start sys fin pl bs ->Yj47 start sys pl bs ->YoA start fin bo arr pl rows n bs cell/\Yj fin bo 64=Yj sys bo 64.
Proof.
intros D start U P Rb Pl Root Run Cut Sponge Low KeyLo Early Join Marked Link Cat Refresh Passed Addr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YhWY input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell D Rb Pl Root Run Cut U P Low Early Join Cat)as(CatF&Count&_).
destruct(Yj2Z start sys fin rv lower bs pl rows n bo arr cell M B U P Root Run Cut Sponge Join Marked)as(CacheF&dir& (Reads&Zones) &Order).
split;[|exact Count].
split;[|split;[intros hp _ _;exact(Yj4C start sys fin rv lower bs pl rows n bo arr cell M B U P Root Run Cut Sponge Join Refresh)|]].
2:{ intros b1 key p Rb1 In Bind Spot PlRoom Room;exact(eq_trans(Passed b1 key p Rb1 In Bind Spot PlRoom Room)(Addr b1 key p Rb1 In Bind Spot PlRoom Room)). }
split;[exact CatF|split;[exact CacheF|split;[exact Link|split;[exact(YhdK fin dir Reads Zones)|]]]].
assert(Key:FLOOKUP(globals fin)YbC=FLOOKUP(globals sys)YbC).
{ exact(Yar _ _(proj1 builder_key_checks)(body,sys)
(YP _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Run). }
intros buf Name w q(hp&H&_&_&_&Cw).
change(FLOOKUP(globals fin)YbC=Some(ValWord buf))in Name.
exact(Order buf ltac:(rewrite<-Key;exact Name)hp w q H Cw).
Qed.
End Q1C.
Module QRp.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg QgT Qm0 Qtt QcoS Qtz.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Lemma Yj4E(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped s ->Yl t=Yl s ->YoA start s bo arr pl rows n bs cell ->YoA start t bo arr pl rows n bs cell.
Proof.
intros KeyLo M E C;pose proof C as((Cat&_) &_).
pose proof Cat as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
assert(G:globals t=globals s)by exact(f_equal(@globals _ _)E).
refine(Yj48 start s t bo arr pl rows n bs cell hp hp M H _(conj(N.le_refl _)(proj2 Range))(fun A=>A)KeyLo(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_ _ C).
- unfold Yo;rewrite G;exact H.
- intros a _ _ _;exact(f_equal(fun z=>memory z a)E).
- intros k _;now rewrite G.
Qed.
 
Theorem Yj4F(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell rv:mapped s ->w2n pl+64<=w2n bo ->w2n bs+80<=w2n bo ->
(forall idx,YFw s bo arr idx ->w2n idx<8) ->(forall hp,Yo s hp ->aligned 3 hp) ->evaluate(Yi guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Yj2O start s bo arr pl rows n bs cell ->Yj2O start t bo arr pl rows n bs cell.
Proof.
intros M PlBefore BsBo Bound Al0 Run(Cat&Cache&Link&Seed&Buf).
pose proof(YhT1 s t bo arr pl rows n bs cell rv M PlBefore Bound Cat Run)as CatT.
pose proof Cat as((Bs&_) & (idx&Journal) &Indexed&hp&directory&parts&records&zones&keybuf&floor&Dir&_&Address&Arr&KbName&KeyEnd&Block&_&Keybuf&_).
pose proof(proj1 Dir)as H;pose proof(Al0 hp H)as Alhp;pose proof(Bound idx Journal)as Small.
pose proof(YczD _ _ _ _ Journal)as Output.
pose proof Journal as(h0&key0&log0&bs0&tab0&Old&_&_&_&_&_&_&BoArr&Out&_).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Out as(_&_& (q0&Q0&Fit&Hi) &_);rewrite H in Q0;injection Q0 as<-.
destruct(Yefh s t hp bo arr idx rv M H Output Small Run)as(top&Gl&Grow&_&_).
pose proof(Yefj s t hp bo arr idx rv M H Output Small Run)as Keep.
assert(T:Yo t top)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Span:w2n hp<=w2n top<=w2n Yz)by lia.
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Names:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;apply Keys;intros ->;revert In;vm_compute;intuition discriminate. }
assert(Below:forall b len,w2n b+len<=w2n bo ->w2n b+len<=w2n hp ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len B1 B2;apply(Keep b len B2);unfold YV;left;lia. }
assert(Safe:forall b len,w2n arr+128<=w2n b ->w2n b+len<=w2n hp ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len B1 B2;apply(Keep b len B2);unfold YV;right;lia. }
pose proof Indexed as(h4&log4&bk&items&r4&P4&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yo in P4;rewrite H in P4;injection P4 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BoR:YDn bs pl rows n log4 bo arr bk bo 72)by(unfold YDn,Ybq,journal_output_regions,YKw;auto 12).
assert(ArrR:YDn bs pl rows n log4 bo arr bk arr 128)by(unfold YDn,Ybq,journal_output_regions,YKw;auto 12).
assert(ItemKeep:forall q,List.In q items ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros q In b len Sg;pose proof(Yde s hp q b len(proj1(proj1 Group q In))Sg)as(_&Roof).
pose proof(proj2(proj1 Group q In)bo 72 b len BoR Sg)as A1;pose proof(proj2(proj1 Group q In)arr 128 b len ArrR Sg)as A2.
apply(Keep b len Roof);unfold YV in*;tauto. }
assert(BindT:List.Forall2(YaR t bs)(block_rows++[YaF])items)by(exact(ProofBatch0075.QS0.Yefl s t bs hp items ltac:(lia)Dom(Below bs 80 BsBo ltac:(lia))Bind)).
assert(ItemReady:forall q,List.In q items ->YaB t top q).
{ intros q In;pose proof(proj1(proj1 Group q In))as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfL s t hp top _ _ _(table_lanes q)_ Content(proj1 Span)Width eq_refl Dom Byte _).
intros b n0 a Sg;exact(ItemKeep q In b n0 Sg a). }
assert(LinkT:YcG t bs).
{ destruct Link as(h1&item&P&Cell&R&Width).
unfold Yo in P;rewrite H in P;injection P as<-.
assert(In0:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Bind In0)as(pre&q&post&ListEq&Sq&_).
assert(In:List.In q items)by(rewrite ListEq;apply in_elt).
pose proof(YaQ s hp q(proj1(proj1 Group q In)))as Ready.
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Cell)as C1;pose proof(proj2 Sq)as Q;cbn[YaF record_offset]in Q;congruence. }
subst item;exists top,q;split;[exact T|split;[split;[rewrite Dom;exact(proj1 Cell)|]|split;[|exact Width]]].
- unfold Yj;rewrite(Below bs 80 BsBo ltac:(lia));[exact(proj2 Cell)|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp top q(proj1 Span));apply(Yeq s t hp q R Dom Byte).
intros b len x Sg C;exact(ItemKeep q In b len Sg x C). }
destruct Cache as(h1&world&item&Ptr&Work&Wc&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Wlo:sourceBase<=w2n world).
{ pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(Yk3 s hp world item Wlo Wc)as CFit.
pose proof Wc as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(CFit world 40(or_introl(conj eq_refl eq_refl)))as WFit.
assert(WcT:YbX t top world item).
{ refine(Yiz s t hp top world item Wc(proj1 Span)(Keys(strlit "ws")ltac:(discriminate))Dom Byte _).
intros b len a Reg C;specialize(CFit b len Reg).
destruct Reg as[(-> & ->)|Sg];[refine(Below world 40 _ _ a C);lia|].
destruct(Gap b len Sg)as[Early|[Late _]];[refine(Below b len _ _ a C)|refine(Safe b len _ _ a C)];lia. }
assert(CacheT:YdW start t bs arr).
{ exists top,world,item;refine(conj T(conj Work(conj WcT(conj _ _)))).
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;refine(Below a 8 _ _ a _);[lia|lia|unfold YB;lia].
- intros b len Sg;destruct(Gap b len Sg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
intros z xs Slots Ready.
assert(E:xs=items)by(exact(YuK t z top bs _ xs items Slots BindT Ready ItemReady)).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))). }
assert(LiveS:YaC s world item)by(exists hp;split;[exact H|split;[exact Alhp|split;[lia|exact(conj Wlo Wc)]]]).
assert(LiveT:aligned 3 top ->YaC t world item)by(intro Altop;exists top;split;[exact T|split;[exact Altop|split;[lia|exact(conj Wlo WcT)]]]).
assert(OutT:forall b len,YhZ s b len ->YhZ t b len).
{ intros b len O w q Lq;pose proof Lq as(h3&P3&Altop&_).
unfold Yo in P3,T;rewrite T in P3;injection P3 as<-.
exact(Yj1l s t world item b len LiveS(LiveT Altop)O w q Lq). }
assert(Sub:forall b len,YcS(YhZ s)hp b len ->YcS(YhZ t)top b len)by(intros b len(L&O);split;[lia|exact(OutT b len O)]).
split;[exact CatT|split;[exact CacheT|split;[exact LinkT|split]]].
- intros h2 dir H2 Name;unfold Yo in H2,T;rewrite T in H2;injection H2 as<-.
rewrite Names in Name by(unfold YhC;cbn[List.In];tauto).
destruct(Seed hp dir H Name)as(h3&ps&rs&zs&D&Pieces&Ix&Ls).
pose proof(proj1 D)as P3;unfold Yo in P3;rewrite H in P3;injection P3 as<-.
assert(dir=directory)by(pose proof(proj1(proj2 Dir))as Q;rewrite Name in Q;injection Q;auto);subst dir.
destruct Indexed as(h5&log5&bk5&items5&r&P5&_&_&_&_&_&_&_&_&_&Nr&_&Late&Rr&_&_).
unfold Yo in P5;rewrite H in P5;injection P5 as<-.
set(need:=Yte s hp directory).
assert(PieceKeep:forall b len,Yen s hp directory ps need zs b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Pc;pose proof(YG6 s hp directory ps parts records zs zones b len Dir Pc)as Q.
destruct(Ynk s hp directory parts records zones Dir b len Q)as(_&_&Last).
pose proof(Yu2 s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Q)as Begin.
refine(Safe b len _ Last);lia. }
pose proof(YK3 s hp directory ps rs zs D)as Dm.
assert(RowsKeep:Yhb2 s hp directory ps need zs(YcS(YhZ s)hp)).
{ split;[|split;[exact Ix|]].
- intros b len Pc;exact(Pieces b len(YG6 s hp directory ps ps rs zs zs b len D Pc)).
- intros ad R k;exact(Ls ad(R _ _ _ D)k). }
assert(IxT:YaB t top r).
{ pose proof Rr as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfL s t hp top _ _ _(table_lanes r)_ Content(proj1 Span)Width eq_refl Dom Byte _).
intros b n0 a Sg;pose proof(Yde s hp r b n0 Rr Sg)as(Lo&Hi2);refine(Safe b n0 _ Hi2 a);lia. }
exists top,ps,need,zs;split.
+refine(Yps s t hp top directory ps ps need zs Dm M Dom Byte T(proj1 Span)(or_introl eq_refl)_ PieceKeep).
apply Names;unfold YhC;cbn[List.In];tauto.
+destruct(Yhb3 s t hp top directory ps ps need zs _ r Dm RowsKeep PieceKeep Nr(Names(Yag false)ltac:(unfold YhC;cbn[List.In];tauto))Rr IxT)as(A&B&C).
split;[intros b len Pc;exact(Sub b len(A b len Pc))|split].
*intros q Nq Rq b len Seg;exact(Sub b len(B q Nq Rq b len Seg)).
*intros ad R j;exact(YD6 t _ _ ad _ _ Sub(C ad R j)).
- intros buf Name w q Lq;rewrite Names in Name by(unfold YhC;cbn[List.In];tauto).
pose proof Lq as(h3&P3&Altop&_);unfold Yo in P3,T;rewrite T in P3;injection P3 as<-.
destruct(live_cache_unique t world item w q(LiveT Altop)Lq)as(<- & <-);exact(Buf buf Name world item LiveS).
Qed.
 
Theorem Yj4G(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell rv:mapped s ->w2n pl+64<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bs+80<=w2n(YE bs) ->
(forall idx,YFw s bo arr idx ->w2n idx<8) ->(forall hp,Yo s hp ->aligned 3 hp) ->evaluate(Yi guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YoA start s bo arr pl rows n bs cell ->YoA start t bo arr pl rows n bs cell.
Proof.
intros M PlBefore KeyBo KeyLo Bound Al0 Run(Base&Arch&Addr).
split;[exact(Yj4F start s t bo arr pl rows n bs cell rv M PlBefore ltac:(lia)Bound Al0 Run Base)|].
pose proof Base as(Cat&Cache&_).
pose proof Cat as((Bs&_) & (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&KeyEnd&_).
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Small.
pose proof(YczD _ _ _ _ Journal)as Output.
pose proof Journal as(h0&key0&log0&bs0&tab0&Old&_&_&_&_&_&_&BoArr&Out&_).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Out as(_&_& (q0&Q0&Fit&Hi) &_);rewrite H in Q0;injection Q0 as<-.
destruct(Yefh s t hp bo arr idx rv M H Output Small Run)as(top&Gl&Grow&_&_).
pose proof(Yefj s t hp bo arr idx rv M H Output Small Run)as Keep.
assert(T:Yo t top)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
2:{ intros b key p Rb In Bind Spot PlRoom Room.
assert(Low:88<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1 Spot)as SpP.
refine(eq_trans(Keep p 8 ltac:(lia)_ _ p _)(Addr b key p Rb In Bind Spot PlRoom Room));[| |unfold YB;lia].
all:unfold YV;lia. }
intros q Q AlQ;unfold Yo in Q,T;rewrite T in Q;injection Q as<-;change(Yo t top)in T.
refine(Yj2e start s t bo arr pl rows n bs cell hp top M H T ltac:(lia)AlQ KeyLo ltac:(lia)Dom Byte _ _ Cat Cache(Arch hp H(Al0 hp H))).
- intros a L E W;refine(Keep a 8 E _ _ a _);[| |unfold YB;lia].
all:unfold YV;lia.
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[exfalso|reflexivity].
first[subst k|rewrite<-Eq in In|rewrite Eq in In];revert In;vm_compute;intuition discriminate.
Qed.
 
Theorem Yj4H(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->w2n pl+64<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bs+80<=w2n(YE bs) ->cap<8 ->Yvo s bo arr cap ->
(forall hp,Yo s hp ->aligned 3 hp) ->YoA start s bo arr pl rows n bs cell ->evaluate(If g call panLang.Skip,s)=(None,t) ->YoA start t bo arr pl rows n bs cell.
Proof.
intros call M Before KeyBo KeyLo Cap Count Al State Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact State].
unfold call in Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yi guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:Yvo en bo arr cap)by(exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count)).
assert(Bound:forall idx,YFw en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhT2 en bo arr cap idx EnCount J);lia).
refine(Yj4E start z(set_locals(locals s)z)bo arr pl rows n bs cell KeyLo(YQ _ _ _ _ Body M)eq_refl _).
refine(Yj4G start en z bo arr pl rows n bs cell rv M Before KeyBo KeyLo Bound Al Body _).
exact(Yj4E start s en bo arr pl rows n bs cell KeyLo M eq_refl State).
Qed.
End QRp.
Module Qcoq.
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
Import lemmas.
Import alignment.
Import words alignment.
Import SourceSemantics Parameters.
Import extra.
Import Qeb Qb1 QgN QcI Qn7 QhH Qcy Qar QY QT Qag Qym QNT QU Qav QBY Qaj QlU Qb7 QOh QQ QML QFl QHm Qab Qai Qc9 QiQ Qaf QJ QaV Qb8 Qac QcSg QcSi QcSf QcSh Qbm Qcn QbnE Qaa QN Qas QG Qaz Qcj Qgc Qgn QcF QFI Qax Qcz QbT Qii Qjg Qne Qog Qob Q1B.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Example address_keeps_cache_pointer:keeps_key(strlit "ws")Ynm(Yi guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj4I {F}(start out s:state 64 F)p:code start=Yh ->reached QG.entry_call start Yas out ->reached Yas out p s ->FLOOKUP(globals s)YaH=FLOOKUP(globals out)YaH.
Proof.
intros C Out At;exact(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(YP _ _ C _ _ Out)output_keeps_nibble At)).
Qed.
Theorem Yj4J input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item(extra:word 64->N->Prop):
(forall b len,YnZ ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas sys ->reached Yas sys after_block_read s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->Yba start ws ->YbX s tx ws item ->Ycf s ws bs ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
YbX t tx ws item/\Ycf t ws bs.
Proof.
intros Incl D start Sys At U P Layout(Sp&_&_&nib&K&Low)Cache Place Run Cut.
pose proof Layout as((hp&old&fresh&Ptr&Al&Hi&BT&TH&_) &Bounds&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Site)as C.
pose proof(eq_trans(eq_trans(Yj4I start sys s _(evaluate_decls_functions _ guestAst s0 D)Sys At)(YiwW input ctxt s0 k sys D Sys))K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(YjW s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia)ltac:(lia)U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct(Yhw after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
pose proof(Yd7h input ctxt s0 k s t lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv
D Site Nib ltac:(lia)U P(proj1 Layout)ltac:(lia)Run Cut)as Group.
refine(YZ0 s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia)Dom Byte _).
intros;apply Keep;lia.
- split.
+refine(Yiz s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yar _ _(proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J[L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_&_&Bound).
apply Keep;[|lia]. destruct J as[(-> &_)|Seg];[lia|].
pose proof(Yt4 s tx item b len(YaQ _ _ _ Ready)Seg);lia.
+exists lo,hi;split;[exact Min|].
apply(Yrr s t ws bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Theorem Yj4K input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv(extra:word 64->N->Prop):
(forall b len,YnZ ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas sys ->reached Yas sys block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra st ->Yba start ws ->YbX st tx ws item ->Ycf st ws bs ->Ya st(strlit "addr")target ->YiN9 bs target extra ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ycy bs pl rows n bo arr tx log buf extra last/\
YbX last tx ws item/\Ycf last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf extra u/\
YbX u tx ws item/\Ycf u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(Ypq _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Packet(Yl last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(Yl en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct MarkG as(L&C&B).
pose proof(YiNC en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key(or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(Yl before));rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw&Cw&Bw).
change(Packet(Yl last));rewrite Exit.
exact(Yj4J input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl
D Sys(Yn _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
Theorem Yj4L input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(extra:word 64->N->Prop):
(forall b len,YnZ world item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas sys ->reached Yas sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->Yba start world ->YbX ex tx world item ->Ycf ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->Ycy bs pl rows n bo arr tx log buf extra ex ->Ya ex(strlit "addr")target ->YiN9 bs target extra ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->Ycy bs pl rows n bo arr tx log buf extra ef/\
YbX ef tx world item/\Ycf ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(YcvL _ _ _ _ target ev(reached_root _ ex)(proj1 Mex)KeyEx Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf extra u/\
YbX u tx world item/\Ycf u world bs).
assert(Step:forall x y,mapped x ->Packet x ->Ya x(strlit "addr")target ->evaluate(YdZ 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx(L&C&Q)A R.
exact(YiNC x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A(or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(Yl mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(YQ _ _ _ _ Mark Mm)as Ma.
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(Yya _ _ after result target value AfterAt(proj1 Ma)AddrA After)as[Hit|(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final)].
- change(Packet(Yl result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(Yl second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout&Ready&Place).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc5 second st None _ _ Second)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(Yl result));rewrite Final.
exact(Yj4K input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl
D At(Yn _ _ _ _ _ _ SiteEx St)U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr&Cr&Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2&old2&fresh2&Ptr2&Al2&Hi2&Fit2&TFit2&B2&_).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next&Hn&Span2&Ts2&Dom&Byte&Keep).
pose proof(Yn _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(Yn _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(YYq start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ pose proof(proj1 Init)as(h0&o0&f0&_&_&_&_&_&BsEx&_).
rewrite B2,<-BsEx;exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_ext_code_of)ex _ lookup(proj1 Mex)ltac:(vm_compute;reflexivity)Site)). }
assert(Gl:Ya1 lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ apply(Yd4u result lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(Yo7 input ctxt s0 k sys _ lookup D At SiteM)as(owner2&B3&Buf).
pose proof Gl as(h3&o3&f3&_&_&_&_&_&BG&_);rewrite BG in B3;injection B3 as<-.
pose proof(YZ0 result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn(proj1 Span2)Dom Byte(fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mex)address_keeps_cache_pointer Site)).
rewrite(Yar _ _(proj1 decoder_keeps_ws) (YmT(Yi guestFn_get_account_optional),after)
(proj1 Ma)ltac:(vm_compute;reflexivity)_ result After).
symmetry;exact(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mex)address_keeps_cache_pointer AfterAt)). }
assert(Cl:YbX lookup tx world item).
{ refine(YB8 result lookup tx tx world item Cr(N.le_refl _)Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:Ycf lookup world bs).
{ destruct Pr as(lo&hi&Min&Forest).
pose proof Forest as(tab0&_&_&_&_&Eq&End&_).
pose proof Cr as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrr result lookup world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia. }
pose proof(YiND lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl(path_mapped _ _ _ _ M CodeAt)Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(Yl ef));rewrite Ef;exact Fin.
Qed.
End Qcoq.
Module Qcor.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QnM Qfd Qhz QkS Qep QFR QOr.
Import QYx.
Import Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QfO QAM QDu Q8p.
Import QMV Qdo QZ.
Import Q9y QBa Q9x QSh QDd Qa3.
Import Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY QaQ Qbd Q9G QCJ QeT QSb Q2G Q2t Qvm QwC Qdh QUt QX2 Qcge Qcgg QWP QO2 Qsj QMH Q99 QK0 Qkm Qvv Qas QbA QcnX Qad Qcn Qab Qne Qb8x QfM Qcni Qcnd Qcnf QUC Qtz Q3i QchK QchI QchH Q97 QTH QU8 QrD QYo QaW QPm Qc8y Qcan Q29 QfG QMJ Qls Qmm Q4n QchT.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qb9 Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qcj Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv Qvm QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition Yj4M(s t:S)(bs hp arr:word 64):=forall q,target_clear s bs hp arr q ->Yb9(YZ q)s t.
 
Lemma Yj4N(s t:S)bo arr pl rows n bs cell hp dir P:YbR s bo arr pl rows n bs cell ->Yo s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->Yih s(YcS(YhZ s)) ->w2n bs+80<=w2n(YE bs) ->YZa s bs hp arr P ->Yj4M s t bs hp arr ->exists ps rs zs ix,YcM s hp dir ps rs zs/\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) /\YaB s hp ix/\
forall c l,Yen s hp dir ps rs zs c l \/YZ ix c l ->forall a,YB c l a ->memory t a=memory s a.
Proof.
intros Cat H Bal Seed KeyLo ClearP Tar.
pose proof Cat as(_&_&Indexed&h1&directory&parts&rec2&zones2&keybuf&floor&Dir&Views&Address&Arr&_&KeyEnd&_).
pose proof(proj1 Dir)as P1;unfold Yo in P1,H;rewrite H in P1;injection P1 as<-;change(Yo s hp)in H.
assert(directory=dir)by(pose proof(proj1(proj2 Dir))as Q;rewrite Bal in Q;now injection Q);subst directory.
pose proof Indexed as(h5&log5&bk5&items&ix&P5&_&_&_&_&_&RowsS&GroupS&_&_&NameI&_&LateI&ReadyI&ApartI&_).
unfold Yo in P5,H;rewrite H in P5;injection P5 as<-;change(Yo s hp)in H.
destruct(Seed hp dir H Bal)as(h3&ps&rs&zs&D&Pieces&Ix&_).
pose proof(proj1 D)as P3;unfold Yo in P3,H;rewrite H in P3;injection P3 as<-;change(Yo s hp)in H.
pose proof(YK3 s hp dir ps rs zs D)as Dm.
set(need:=Yte s hp dir)in*.
assert(ToCat:forall c l,Yen s hp dir ps need zs c l ->Yen s hp dir parts rec2 zones2 c l)by(intros c l J;exact(YG6 s hp dir ps parts rec2 zs zones2 c l Dir J)).
assert(ToSeed:forall c l,Yen s hp dir ps need zs c l ->Yen s hp dir ps rs zs c l)by(intros c l J;exact(YG6 s hp dir ps ps rs zs zs c l D J)).
set(R:=fun c l=>(Yen s hp dir ps need zs c l \/YZ ix c l) \/P c l).
assert(ReadyS:forall r,List.In r items ->YaB s hp r)by(intros r I;exact(proj1(proj1 GroupS r I))).
assert(High:forall c l,Yen s hp dir ps need zs c l \/YZ ix c l ->w2n arr+128<=w2n c/\24<=l/\w2n c+l<=w2n hp).
{ intros c l[J|J].
- pose proof(ToCat c l J)as J2.
destruct(Ynk s hp dir parts rec2 zones2 Dir c l J2)as(B1&B2&Roof).
pose proof(Yu2 s hp dir parts rec2 zones2 floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address c l J2).
repeat split;[lia|exact B2|exact Roof].
- pose proof(Yde s hp ix c l ReadyI J);pose proof(YYx s hp ix c l ReadyI J);lia. }
pose proof ClearP as(C1& (pb&pn&Pb&Pn) & (w&prev&Lw&Aw) &C4).
assert(ClearR:YZa s bs hp arr R).
{ split;[|split;[|split]].
- intros c l[J|J];[exact(High c l J)|exact(C1 c l J)].
- exists pb,pn;split;[right;exact Pb|exact Pn].
- exists w,prev;split;[exact Lw|].
intros b k c l Sb[[J|J]|J];[| |exact(Aw b k c l Sb J)].
+pose proof(proj2(Pieces c l(ToSeed c l J))w prev Lw b k Sb);unfold YV in*;tauto.
+pose proof(proj2(Ix ix NameI ReadyI c l J)w prev Lw b k Sb);unfold YV in*;tauto.
- intros u Snap hu old O Ru r I b k c l Sb[J|J];[|exact(C4 u Snap hu old O Ru r I b k c l Sb J)].
destruct(High c l J)as(_&_&Roof).
destruct(N.lt_ge_cases(w2n b)(w2n hp))as[Early|Late];[|right;lia].
destruct(Y6U s u bs hp hp items RowsS ReadyS Snap hu old O Ru r I b k Sb Early)as(r0&I0&S0).
destruct J as[J|J].
+destruct(proj1 Views items RowsS ReadyS r0 I0 b k S0)as(Cov&Rec&Zon).
pose proof(YCc s hp dir parts rec2 zones2 b k(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rec Zon c l(ToCat c l J)).
unfold YV in*;tauto.
+refine(ApartI b k c l _ J);unfold YMr;right;right;exists r0;auto. }
exists ps,need,zs,ix;split;[exact Dm|split;[exact NameI|split;[exact ReadyI|]]].
intros c l J a W.
refine(Yiqf s s t bs hp arr R ltac:(lia)ltac:(lia)ClearR _ c l a(or_introl J)W).
intros q Cq p k Sq _ x Wx;exact(Tar q Cq p k x Sq Wx).
Qed.
 
Theorem Yj4O(s t:S)bs pl rows n bo arr tx log builder hp ws item Inner:Yo s hp ->tx=hp ->memaddrs t=memaddrs s ->be t=be s ->YaC s ws item ->YHC s bs arr(YxS bs item)Inner ->account_snapshot s t bs hp ->Yj4M s t bs hp arr ->Ya1 t bs pl rows n bo arr tx log builder ->Yb1 t tx ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n hp ->
(forall h old fresh,Yo t h ->List.Forall2(YaR t bs)(block_rows++[YaF])old ->List.Forall2(YaR t tx)tx_rows fresh ->YdQ t h(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall r,List.In r(old++fresh) ->Yaw(YnZ ws item)r) ->YHC t bs arr(YxS bs item)Inner.
Proof.
intros H ->Dom Byte Live Reg Snap Tar Active Fields Bs88 KeyLo KeyArr ArrH CacheAp.
pose proof Reg as(z&h&rowsz&peers0&own&oldTx&Top&Prefix&Extra&InnersZ&Grow&DomZ&ByteZ&Slots&KeptZ&Each).
pose proof(Grow hp H)as Hh.
pose proof Top as(Hz&_&_&_&_&RowsZ&_&ReadyZ& (GrpZ&PairZ) &NdZ&GapZ&BoundZ&_).
pose proof(YXa z s bs hp h rowsz RowsZ ReadyZ Slots(fun r I=>KeptZ r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as Seed.
assert(Clear:forall q,List.In q peers0 ->YaB z h q ->target_clear s bs hp arr q)by(intros q I R;exact(YRy z s h own bs oldTx arr rowsz peers0 hp ws item q Top Prefix Live Extra Hh Seed I R)).
assert(Kept:forall q,List.In q peers0 ->YaB z h q ->Yb9(YZ q)z t).
{ intros q I R c l a Seg W;exact(eq_trans(Tar q(Clear q I R)c l a Seg W)(KeptZ q(in_or_app _ _ _(or_intror I))R c l a Seg W)). }
destruct(Yj3x(Yj3y z h bs)peers0)as(peers&Mem&NdM).
pose proof Active as(top&old&fresh&Ht&Al&Cap&BsTx&TxTop&Bs&Ts&RowsT&FreshT&NdT&GrpT&BoundsT).
assert(DomT:memaddrs t=memaddrs z)by(rewrite Dom;exact DomZ).
assert(ByteT:be t=be z)by(rewrite Byte;exact ByteZ).
assert(ReadyT:forall r,List.In r(old++fresh) ->YaB t top r)by(intros r I;exact(proj1(proj1 GrpT r I))).
assert(FreshLow:forall r,List.In r fresh ->forall c l,YZ r c l ->w2n hp+72<=w2n c).
{ intros r I c l Seg;destruct(Yiwv t hp tx_rows fresh r FreshT I)as(row&Ir& (_&Cr) &_).
pose proof(Fields _ _ Ir Cr).
pose proof(Yt4 t top r c l(YaQ _ _ _(ReadyT r(in_or_app _ _ _(or_intror I))))Seg);lia. }
assert(PeerT:forall q,List.In q peers ->List.In q peers0/\Yau q=32/\YaB z h q/\Yzz z bs(Yx q))by(intros q I;apply Mem in I as(I&W&R&T);auto).
assert(PeerR:forall q,List.In q peers ->YaB t top q).
{ intros q I;destruct(PeerT q I)as(I0&_&R&_).
refine(Yst z t h top q R ltac:(lia)DomT ByteT _);intros c l a Seg W;exact(Kept q I0 R c l a Seg W). }
assert(OldPeer:forall r q,List.In r old ->List.In q peers ->Yaw(YZ r)q).
{ intros r q I J;destruct(PeerT q J)as(J0&_&R&_).
exact(proj2(proj2(proj2(Clear q J0 R)))t Snap top old RowsT(fun x K=>ReadyT x(in_or_app _ _ _(or_introl K)))r I). }
assert(FreshPeer:forall r q,List.In r fresh ->List.In q peers ->Yaw(YZ r)q).
{ intros r q I J b k c l Sr Sq;destruct(PeerT q J)as(J0&_&R&_).
pose proof(proj1(Clear q J0 R)c l Sq);pose proof(FreshLow r I b k Sr);right;lia. }
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder hp)hp)in*.
set(own0:=fun b k=>(b=bs/\k=80) \/(b=hp/\k=72) \/(b=(n2w 88:word 64) /\k=w2n bs+80-88) \/YxS bs item b k).
assert(Ob:forall b k,(b=bs/\k=80) \/(b=hp/\k=72) \/(b=(n2w 88:word 64) /\k=w2n bs+80-88) ->owns b k)by(intros b k[E|[E|E]];[left;left;exact E|right;exact E|left;unfold Ybq;tauto]).
assert(CacheB:forall b k,YxS bs item b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k(Seg&_);pose proof Live as(h3&P3&_&_&Wlo&Wc).
unfold Yo in P3,H;rewrite H in P3;injection P3 as<-.
pose proof(Yk3 s hp ws item Wlo Wc b k(or_intror Seg));assert(88<=sourceBase)by(vm_compute;discriminate).
lia. }
assert(HeadIn:forall q:table_instance,YZ q(Yx q)88)by(intros q;left;split;reflexivity).
pose proof(YYD s t bs hp arr _ _ Reg ArrH Snap)as Gap.
assert(TopT:YhE t top own0 bs hp arr old(fresh++peers)).
{ refine(conj Ht(conj Al(conj Cap(conj Bs(conj Ts(conj RowsT(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))))))))).
- intros spec I;destruct(row_member t hp tx_rows fresh spec FreshT I)as(q&J&R);exists q;split;[apply in_or_app;left;exact J|exact R].
- intros r I;exact(ReadyT r(in_or_app _ _ _(or_introl I))).
- rewrite List.app_assoc;split.
+intros r I;apply in_app_or in I as[I|I].
*split;[exact(YaQ _ _ _(ReadyT r I))|].
intros b k c l[E|[E|[E|J]]]Seg.
-- exact(proj2(proj1 GrpT r I)b k c l(Ob b k(or_introl E))Seg).
-- exact(proj2(proj1 GrpT r I)b k c l(Ob b k(or_intror(or_introl E)))Seg).
-- exact(proj2(proj1 GrpT r I)b k c l(Ob b k(or_intror(or_intror E)))Seg).
-- exact(CacheAp top old fresh Ht RowsT FreshT GrpT r I b k c l(or_intror(proj1 J))Seg).
*split;[exact(YaQ _ _ _(PeerR r I))|].
destruct(PeerT r I)as(I0&_&R&_).
intros b k c l J Seg;pose proof(proj1(Clear r I0 R)c l Seg)as Lim.
destruct J as[(-> & ->)|[(-> & ->)|[(-> & ->)|J]]].
-- left;lia.
-- right;lia.
-- left;change(w2n(n2w 88:word 64))with 88;lia.
-- exact(proj2(GrpZ r(in_or_app _ _ _(or_intror I0)))b k c l(Extra b k J)Seg).
+intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
*exact(proj2 GrpT r q I J Ne).
*apply YBD;apply in_app_or in I as[I|I];[exact(OldPeer r q I J)|exact(FreshPeer r q I J)].
*apply in_app_or in J as[J|J];[exact(OldPeer q r J I)|exact(FreshPeer q r J I)].
*destruct(PeerT r I)as(I0&_);destruct(PeerT q J)as(J0&_).
exact(PairZ r q(in_or_app _ _ _(or_intror I0))(in_or_app _ _ _(or_intror J0))Ne).
- rewrite List.app_assoc,List.map_app;apply List.NoDup_app;[exact NdT| |].
+apply NdM;rewrite List.map_app in NdZ;exact(List.NoDup_app_remove_l _ _ NdZ).
+intros a I J;apply in_map_iff in I as(r& <- &I);apply in_map_iff in J as(q&E&J).
assert(A:Yaw(YZ r)q)by(apply in_app_or in I as[I|I];[exact(OldPeer r q I J)|exact(FreshPeer r q I J)]).
pose proof(A _ _ _ _(HeadIn r)(HeadIn q))as B;rewrite E in B;unfold YV in B;lia.
- rewrite List.app_assoc;intros r I;apply in_app_or in I as[I|I];[apply in_app_or in I as[I|I]|].
+intros b k c l(-> & ->)Seg;exact(Gap top old RowsT(fun x K=>ReadyT x(in_or_app _ _ _(or_introl K)))r I c l Seg).
+intros b k c l(-> & ->)Seg;pose proof(FreshLow r I c l Seg);unfold YV,Yc6;left;lia.
+destruct(PeerT r I)as(I0&_);exact(GapZ r(in_or_app _ _ _(or_intror I0))).
- intros b k[E|[E|[E|J]]].
+exact(BoundsT b k(Ob b k(or_introl E))).
+exact(BoundsT b k(Ob b k(or_intror(or_introl E)))).
+exact(BoundsT b k(Ob b k(or_intror(or_intror E)))).
+destruct(CacheB b k J)as(A1&A2&A3);repeat split;[exact A1|exact A2|lia].
- lia.
- lia.
- lia.
- left;split;reflexivity.
- right;left;split;reflexivity. }
destruct(row_member z bs _ rowsz outer_row RowsZ Yj3R)as(br&BrIn&BrRep).
assert(BrZ:YaB z h br)by exact(ReadyZ br BrIn).
assert(OutRow:List.In outer_row block_rows)by(unfold outer_row,block_rows;cbn[List.In];tauto).
assert(SlotZ:Yj z bs 32=panSem.Word(Yx br))by exact(proj2(proj1 BrRep)).
pose proof(proj1(Ych z s t bs hp Seed Snap)outer_row OutRow z h br BrZ SlotZ(fun _ _ _ _ _=>eq_refl))as(SlotT&BrKept).
change(Yj t bs 32=panSem.Word(Yx br))in SlotT.
assert(BrT:YaB t top br).
{ refine(Yst z t h top br BrZ ltac:(lia)DomT ByteT _);intros c l a Seg W;exact(BrKept c l a Seg W). }
assert(Inners:forall later:word 64,w2n h<=w2n later ->YtO t top bs later old peers).
{ intros later Le.
refine(YiPw z t h top bs later rowsz peers old peers br(Yj3z z h bs later rowsz peers0 peers Mem(InnersZ later Le))SlotZ(eq_trans SlotT(eq_sym SlotZ))BrIn BrZ _ ltac:(lia)DomT ByteT BrKept _).
- intros r I E;exact(Ya8 t top top r br(YaQ _ _ _(ReadyT r(in_or_app _ _ _(or_introl I))))(YaQ _ _ _ BrT)E).
- intros r I _ _ _;split;[exact I|];destruct(PeerT r I)as(I0&_&R&_);exact(Kept r I0 R). }
exists t,top,old,(fresh++peers),own0,hp.
refine(conj TopT(conj _(conj _(conj _(conj _(conj eq_refl(conj eq_refl(conj(fun _ _=>eq_refl)(conj(fun _ _ _ _ _ _ _ _=>eq_refl)_))))))))).
- right;right;left;split;reflexivity.
- intros b k J;right;right;right;exact J.
- intros later Le;apply Yj40,Inners;lia.
- intros t1 P1;unfold Yo in P1,Ht;rewrite Ht in P1;injection P1 as<-;lia.
- intros q I W R T;apply in_app_or in I as[I|I].
+exfalso;destruct(Yj41 t top bs top old peers _(Inners top ltac:(lia))T)as(q0&J&E&_).
destruct(PeerT q0 J)as(J0&_&R0&_).
pose proof(proj1(Clear q0 J0 R0)_ _(HeadIn q0));pose proof(FreshLow q I _ _(HeadIn q));rewrite E in*;lia.
+destruct(PeerT q I)as(I0&W0&R0&T0);exact(Each q I0 W0 R0 T0).
Qed.
 
Theorem Yj4P(s t:S)bo arr pl rows n bs cell hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->w2n bs+80<=w2n(YE bs) ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->Yih s(YcS(YhZ s)) ->
(forall ws item,YaC s ws item ->YaC t ws item) ->account_snapshot s t bs hp ->Yj4M s t bs hp arr ->
(forall ws item Inner,YaC s ws item ->YHC s bs arr(YxS bs item)Inner ->YHC t bs arr(YxS bs item)Inner) ->YQ9 s bs arr ->YQ9 t bs arr.
Proof.
intros M H T Span KeyLo Dom Byte Names Cat Seed CacheT Snap Tar RegT(ws&item&buf&last&hp0&dir&origin&packet&registry&regions&records&zones&X&Live&KeyB&Header&Saved&Sources&Clear&Registry).
assert(IdxTrue:FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true))by(apply Names;now left).
assert(IdxFalse:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;unfold YhC;cbn[List.In];tauto).
assert(BalT:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Names;right;unfold YhC;cbn[List.In];tauto).
assert(BufT:FLOOKUP(globals t)YbC=FLOOKUP(globals s)YbC)by(apply Names;right;unfold YhC;cbn[List.In];tauto).
assert(OnlyT:forall x,Yo t x ->x=top)by(intros x P;unfold Yo in P,T;rewrite T in P;now injection P).
pose proof(CacheT ws item Live)as LiveT.
pose proof Saved as(ws0&pl0&msg0&Group&Accounts&Private&Data&X88&BalS&GrowS&DomS&ByteS&KeptS).
set(P:=Yyg last hp0 dir registry regions X packet)in*.
pose proof Cat as(_&_&_&h1&d1&p1&r1&z1&kb1&fl1&_&_&_&ArrF&_&KeyEnd&_).
destruct(Yj4N s t bo arr pl rows n bs cell hp dir P Cat H BalS Seed KeyLo(Clear hp H)Tar)as(ps&rs&zs&ix&DirS&NameI&ReadyI&KeepD).
assert(KeepP:Yb9 P s t).
{ refine(Yiqf s s t bs hp arr P ltac:(lia)ltac:(lia)(Clear hp H)_).
intros q Cq p k Sq _ x Wx;exact(Tar q Cq p k x Sq Wx). }
 
pose proof Sources as(parts1&Buf1&Cover1&Pair1&Free1&CatL&Carry&Orig&OrigS&Named&Stored).
destruct(Stored hp H Header)as(st&NameS&WidthS&ReadyS&TargetS&LowS&CovS).
assert(KeepS:forall c l a,YZ st c l ->YB c l a ->memory t a=memory s a)by(intros c l a J W;exact(Tar st TargetS c l a J W)).
assert(ReadyT:YaB t top st)by exact(Yst s t hp top st ReadyS(proj1 Span)Dom Byte KeepS).
assert(OnlyIx:forall h r,Yo t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx r)) ->YaB t h r ->r=st).
{ intros h r Hr Nr Rr;pose proof(OnlyT h Hr)as ->.
rewrite IdxTrue,NameS in Nr;injection Nr as Ad.
exact(Ya8 t top top r st(YaQ t top r Rr)(YaQ t top st ReadyT)(eq_sym Ad)). }
assert(HeaderT:YFj t bs).
{ exists st;refine(conj(eq_trans IdxTrue NameS)(conj(YqV t top st(YaQ t top st ReadyT))_)).
intros w q Lq c l p k I J Up;destruct(live_cache_unique t ws item w q LiveT Lq)as(_&Eq0);subst q.
destruct Header as(r&N9&Read&Sepr).
assert(r=st).
{ rewrite NameS in N9;injection N9 as Ad;rewrite<-Read,<-Ad.
exact(YqV s hp st(YaQ s hp st ReadyS)). }
subst r;exact(Sepr ws item Live c l p k I J Up). }
assert(ReadyIT:YaB t top ix)by exact(Yst s t hp top ix ReadyI(proj1 Span)Dom Byte(fun c l a J W=>KeepD c l(or_intror J)a W)).
assert(CarryST:Y44 s t dir)by exact(Yhb7 s t hp top dir ps rs zs DirS M Dom Byte T(proj1 Span)BalT(fun c l J=>KeepD c l(or_introl J))).
assert(Move:forall area,YdK s dir area ->YdK t dir area)by(intros area Rd;exact(Yipq s t dir area hp top ps rs zs ix Rd DirS NameI ReadyI M T(proj1 Span)Dom Byte BalT IdxFalse KeepD)).
assert(Back:forall u,account_snapshot t u bs top ->account_snapshot s u bs hp).
{ intros u Q;exact(Ych s t u bs hp Snap(Yj2d t u bs hp top(proj1 Span)Q)). }
exists ws,item,buf,last,hp0,dir,origin,packet,registry,regions,records,zones,X.
refine(conj LiveT(conj(eq_trans BufT KeyB)(conj HeaderT(conj _(conj _(conj _ _)))))).
- exists ws0,pl0,msg0.
refine(conj Group(conj Accounts(conj Private(conj Data(conj X88(conj(eq_trans BalT BalS)(conj _(conj(eq_trans Dom DomS)(conj(eq_trans Byte ByteS)_))))))))).
+intros x Px;pose proof(OnlyT x Px)as ->;pose proof(GrowS hp H);lia.
+intros c l a J W;exact(eq_trans(KeepP c l a(or_introl J)W)(KeptS c l a J W)).
- exists parts1.
refine(conj Buf1(conj Cover1(conj Pair1(conj Free1(conj CatL(conj _(conj _(conj _(conj Named _))))))))).
+intros area Ra;exact(CarryST area(Carry area Ra)).
+intros x r Hr Rr Nr;pose proof(OnlyT x Hr)as ->.
pose proof Nr as Nr0;rewrite IdxFalse,NameI in Nr0;injection Nr0 as Ad.
assert(r=ix)by exact(Ya8 t top top r ix(YaQ t top r Rr)(YaQ t top ix ReadyIT)(eq_sym Ad)).
subst r;exact(Orig hp ix H ReadyI NameI).
+intros x r Hr Nr Rr;rewrite(OnlyIx x r Hr Nr Rr);exact(OrigS hp st H NameS ReadyS).
+intros x Px _;pose proof(OnlyT x Px)as ->.
exists st;refine(conj(eq_trans IdxTrue NameS)(conj WidthS(conj ReadyT(conj _(conj LowS CovS))))).
destruct TargetS as(T1&T2&T3&T4).
refine(conj _(conj T2(conj _ _))).
*intros c l J;destruct(T1 c l J)as(A&B&C);repeat split;[exact A|exact B|lia].
*destruct T3 as(w&q&Lq&Aw);exists w,q;exact(conj(CacheT w q Lq)Aw).
*intros u Q;exact(T4 u(Back u Q)).
- intros x Px;pose proof(OnlyT x Px)as ->.
destruct(Clear hp H)as(C1&C2&C3&C4).
refine(conj _(conj C2(conj _ _))).
+intros c l J;destruct(C1 c l J)as(A&B&C);repeat split;[exact A|exact B|lia].
+destruct C3 as(w&q&Lq&Aw);exists w,q;exact(conj(CacheT w q Lq)Aw).
+intros u Q;exact(C4 u(Back u Q)).
- pose proof(RegT ws item(Yix0 s arr buf P)Live Registry)as Reg1.
refine(Yix4 t bs arr _ _ _ _(fun _ _ J=>J)_ Reg1).
intros q(Parts&Away&Index);split;[|split;[exact Away|]].
+intros c l Seg;destruct(Parts c l Seg)as(A&B&Sd);refine(conj A(conj B _)).
intros x d Px Nd;pose proof(OnlyT x Px)as ->.
assert(d=dir)by(rewrite BalT,BalS in Nd;now injection Nd);subst d.
refine(Yj2c t dir _ _ _(Move _(Sd hp dir H BalS))).
intros p k(J1&J2);split;[lia|exact J2].
+intros x r Hr Nr Rr;rewrite(OnlyIx x r Hr Nr Rr);exact(Index hp st H NameS ReadyS).
Qed.
End Qcor.
Module Qcos.
 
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qa7 Qcy Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qave QfJ Qavg QHA Qcq QeR Qbs Qaq Qcm Qaz Qbv Qae QZ Qb2 Qgn Qgc Qcz QaM.
Import QaYY Qag ProtectedGlobal Qfy QeL QaT Qbi QlU Qjg QdD Qii Qa7.
Local Abbreviation checked:=(Yi guestFn_process_checked_system_transaction).
Import Qc2u.
Theorem Yj4Q input ctxt s0 k out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked sys ->reached checked sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbR sys bo arr pl rows n bs cell ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,w2n YG<=w2n a ->(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n a) ->w2n a+8<=w2n bs ->memory last a=memory en a.
Proof.
intros D start Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Sponge NibOrder Room0.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo7 input ctxt s0 k out checked sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Yvg input ctxt s0 k out checked sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len)by(right;right;right;right;right;split;reflexivity).
assert(W:YB base len a).
{ unfold YB,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Apart:w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a)by(left;lia).
refine(proj2(YeHP bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
destruct(QaYY.Ycx8 input ctxt s0 k sys _ v D Root AtW)as(nibOwner&nib&Owner&Nib&NibBs).
pose proof(YhTA input ctxt s0 k sys _ v D Root AtW)as Eq;rewrite Nib in Eq.
pose proof(NibOrder nib(eq_sym Eq))as NibLow.
pose proof(Yn _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YB in W;lia).
refine(eq_trans _ Seen).
apply(YjW v z a ret(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qcos.
Module Qcot.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv QfO Qm0 QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QcI QnF Qk4 Qep Qa3 Qq2 Qib Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qcor Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation checked:=(Yi guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Lemma Yj4R:keeps_key(Yag true)Yhr Qc2.fresh_tx_call=true/\
keeps_key(Yag true)Yhr ext=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma Yj4S(start s m:state 64 HostMemory.HostMemory)lower tx world item:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Qc2.fresh_tx_call s ->evaluate(Qc2.fresh_tx_call,s)=(None,m) ->FLOOKUP(globals m)(strlit "ts")=Some(ValWord tx) ->Yba start world ->YbX m tx world item ->YaC s world item.
Proof.
intros M Base U P Time Site Fresh Ts Work Ready.
destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call M Base eq_refl Site)as(h&Ptr&Low0&High0&Align).
destruct(YtW start s m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_&Dom&Byte&Words).
unfold Yo in Hv;rewrite Ptr in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(YB8 m s tx tx world item Ready(N.le_refl _) (eq_sym Dom)(eq_sym Byte)_ _).
- symmetry;exact(Yar _ _(proj1 YiLz)(Qc2.fresh_tx_call,s)
(YP _ _(proj1 M)_ _ Site)(proj2 YiLz)_ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
Import Qcos.
 
Theorem Yj4T input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell nib target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->
(forall q,FLOOKUP(globals(YcC start))YaH=Some(ValWord q) ->w2n q+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->Ya s(strlit "target")target ->FLOOKUP(globals e)YaH=Some(ValWord nib) ->w2n nib+64<=w2n target ->aligned 3 target ->YR1 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YoA start s bo arr pl rows n bs cell ->YoA start t bo arr pl rows n bs cell/\forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros D start Out Site U P SpPl NibPl CellBs KeyLo Tg Nib NibT AlT Direct Visit Run Cut((Cat&Cache&Link&Seed&Buffer) &Arch&AddrK).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as ExtAt.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(YaE _ _ _ _ Visit)as Ce.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YhT6 start s e lower bo arr pl rows n bs cell M Base U P ltac:(lia)Root Direct Cat CellBs)as(tx&log&buf&dir&floor&target' &J&BufName&Floor&ArrBuf&AlB&High&Target&Addr&Ge&Ce0).
unfold Ya in Tg,Target;rewrite Tg in Target;injection Target as<-.
pose proof(YhT8 start s target M Base Root Tg)as Sp.
destruct(Ycx7 input ctxt s0 k s target D Root Tg)as(hdr&Name&Near).
pose proof(proj1(proj1 Cat))as Bs;rewrite Bs in Name;injection Name as<-.
assert(Spm:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(S96:96<=sourceBase)by(vm_compute;discriminate).
pose proof Cat as(_&_&_&h9&d9&parts9&records9&zones9&keybuf9&top9&_&_&_&_&_&KeyEnd&_).
assert(CatT:YbR t bo arr pl rows n bs cell).
{ refine(YhTF input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P SpPl NibPl CellBs Cat Direct Visit Run Cut _).
destruct Direct as(mid0&ls0&rt0&Fr&En& ->).
refine(YyU mid0(set_locals ls0(dec_clock mid0))bo arr pl rows n bs cell(YQ _ _ _ _ Fr Ms)eq_refl _).
refine(YeCV start s mid0 lower bo arr pl rows n bs cell M Base U P _ _ Fr Cat);
[change(clock(set_locals ls0(dec_clock mid0)))with(clock mid0-1)in Ct;lia|eapply reached_child;[exact Root|apply seq_left_run]]. }
pose proof(YhTE s e t rv Ms Direct Run)as Globs.
destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
set(e:=set_locals ls(dec_clock mid))in*.
assert(Ts0:lower<=clock s)by lia.
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YHl bs pl rows n bo arr tx log buf cell dir floor e mid eq_refl(conj Ge Ce0))as(Gm&Cm).
pose proof(YhbW start s mid lower bs pl rows n bo arr tx log buf cell dir floor(YcS(YhZ s))Seed M Base FreshAt U P Ts0 Fresh Cat Gm Cm)as Early.
destruct(YiOT bs pl rows n bo arr tx log buf cell dir floor(YcS(YhZ s)tx)CellBs High ltac:(lia)KeyEnd ltac:(lia)input ctxt s0 k out e t target lower rv(fun _=>True)D Out ExtAt(YiOP bs pl rows n bo arr tx log buf cell dir floor(YcS(YhZ s)tx)mid e eq_refl(conj Gm Early))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Addr U P(fun _ _ _ _=>Logic.I)Logic.I(fun _ _ _ _ _ _ _ _=>Logic.I)Run Cut)as((Gt&WithinT) &_).
pose proof Gt as(ht&oldt&fresht&Ht&Alt&Hit&_&TxT&BsT&TsT&BlT&TxRows&_&GrT&_).
assert(Gmbs:FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx))by(pose proof Gm as(_&_&_&_&_&_&_&_&B9&T9&_);exact(conj B9 T9)).
 
assert(Links:Yax mid).
{ apply(Yhs6 start s mid lower M Base FreshAt U P Ts0 Fresh);intros block h1 Bg Hh;rewrite Bs in Bg;injection Bg as<-.
split;[lia|split;[|exact Link]].
destruct(YtW start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&H&TsMid&_).
pose proof Gm as(_&_&_&_&_&_&BsEnd0&_&_&Tm&_).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;rewrite Tm in TsMid;injection TsMid as<-;exact BsEnd0. }
assert(LinksT:Yax t).
{ exact(YiQV input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out ExtAt Ge Ce0 ltac:(lia)Nib NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(lia)Near Addr U P(Ycc mid e eq_refl Links)Run Cut). }
pose proof(proj2(proj2(LinksT bs tx BsT TsT)))as LinkT.
 
pose proof Cache as(h0&world0&item0&H0&Work0&Wc0&Place0&Gap0).
destruct(prior_cache_allocate start s mid lower bs pl rows n bo arr tx log buf M Base U P FreshAt Ts0 Fresh(catalog_entry_prior input ctxt s0 k out _ s bs bo arr pl rows n cell log D Out Site Cat J Cache)Gm)as(world&item&Work&Ready&Place&Gap&Layout).
pose proof Gm as(_&_&_&_&_&_&_&_&_&TsM&_).
pose proof(Yj4S start s mid lower tx world item M Base U P Ts0 FreshAt Fresh TsM Work Ready)as LiveS.
assert(Wlo:sourceBase<=w2n world)by(pose proof(proj1 Work);lia).
assert(Query:YiN9 bs target(YnZ world item))by(left;lia).
destruct(Yj4L input ctxt s0 k out e t lower bs pl rows n bo arr tx log buf world item target rv(YnZ world item)
(fun _ _ H=>H)D Out ExtAt U P Cut KeyLo ltac:(lia)Work Ready Place(fun b len Seg=>proj1(Gap b len Seg))Layout Addr
Query Run)as((_&_&Apart) &ReadyT&PlaceT).
assert(WcT:YbX t ht world item).
{ exact(YB8 t t tx ht world item ReadyT ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(LiveT:YaC t world item)by(exists ht;exact(conj Ht(conj Alt(conj Hit(conj Wlo WcT))))).
assert(Same:world0=world/\item0=item).
{ destruct LiveS as(h1&H1&A1&C1&L1&W1).
refine(live_cache_unique s world0 item0 world item _(ex_intro _ h1(conj H1(conj A1(conj C1(conj L1 W1)))))).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as<-.
exists h0;split;[exact H0|split;[exact A1|split;[exact C1|split;[pose proof(proj1 Work0);lia|exact Wc0]]]]. }
destruct Same as(-> & ->).
split;[|intros hp H;unfold Yo in H,Ht;rewrite Ht in H;injection H as<-;exact Alt].
split;[|split].
3:{ intros b key p Rb In Bind Spot PlRoom Room.
destruct(YtW start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&Hb&TsMid&_&_&_&KeepM).
rewrite TsM in TsMid;injection TsMid as<-.
pose proof(proj1 Spot)as SpP.
refine(eq_trans(Yj4Q input ctxt s0 k out s e t lower bs pl rows n bo arr tx log buf cell dir floor target rv
D Out Site Visit Tg Addr Cat Ge Ce0 CellBs ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)U P Run Cut p SpP(proj1(proj2 Spot))ltac:(lia))_).
exact(eq_trans(KeepM p ltac:(lia)ltac:(lia))(AddrK b key p Rb In Bind Spot PlRoom Room)). }
2:{ intros hp H Al.
pose proof Gm as(hm&_&_&_&_&_&_&TxHm&_).
destruct(YtW start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&Hb&TsMid&_&DomM&ByteM&KeepM).
rewrite TsM in TsMid;injection TsMid as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
pose proof(proj1(proj1 Cat))as _.
assert(Low:88<=w2n bs)by lia.
assert(BsTx:w2n bs+80<=w2n tx)by lia.
assert(TxHt:w2n tx<=w2n ht)by(pose proof Gt as(h7&_&_&P7&_&_&_&F7&_);unfold Yo in P7,Ht;rewrite Ht in P7;injection P7 as<-;lia).
assert(hp=ht)by(unfold Yo in H,Ht;rewrite Ht in H;now injection H);subst hp.
pose proof(YiPn s mid bs pl rows n bo arr tx(proj1(proj2(proj2 Cat)))Hb Low BsTx DomM ByteM KeepM)as SnapM.
pose proof(YdX s mid e bs tx eq_refl SnapM)as SnapE.
assert(Snap:account_snapshot s t bs tx).
{ refine(Ych s e t bs tx SnapE _).
exact(YiQX input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out ExtAt Ge Ce0 ltac:(lia)Nib NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(lia)Near Addr U P(Ycc mid e eq_refl Links)Run Cut). }
assert(Tar:Yj4M s t bs tx arr).
{ intros q Clear c len x Seg Cell.
pose proof(target_ext_code s q input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out ExtAt(YiQT e bs pl rows n bo arr tx log buf target Ge ltac:(lia)Near)Ce0 ltac:(lia)Nib ltac:(lia)ltac:(lia)NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear SnapE(proj1(Ycc mid e eq_refl Links bs tx(proj1 Gmbs)(proj2 Gmbs)))Run Cut c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg);unfold YB in Cell.
exact(eq_trans Same(KeepM x ltac:(lia)ltac:(lia))). }
assert(Fields:Yb1 t tx)by exact(proj1(LinksT bs tx BsT TsT)).
assert(AlTx:aligned 3 tx)by(destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call M Base eq_refl FreshAt)as(h8&P8&_&_&A8);unfold Yo in Hb,P8;rewrite Hb in P8;injection P8 as<-;exact A8).
refine(Yj4P s t bo arr pl rows n bs cell tx ht Ms Hb Ht ltac:(lia)KeyLo(eq_trans DomT DomM)(eq_trans ByteT ByteM)_ Cat Seed _ Snap Tar _(Arch tx Hb AlTx)).
- intros key[<-|In].
+refine(eq_trans(Yar _ _(YVe true)(ext,e)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out ExtAt))(proj2 Yj4R)_ _ Run)_).
exact(Yar _ _(YVe true)(Qc2.fresh_tx_call,s)(proj1 Ms)(proj1 Yj4R)_ _ Fresh).
+destruct(Globs key In)as(A&B);first[exact(eq_trans B A)|congruence].
- intros w q Lq;destruct(live_cache_unique s world item w q LiveS Lq)as(<- & <-);exact LiveT.
- intros w q Inner Lq Reg;destruct(live_cache_unique s world item w q LiveS Lq)as(<- & <-).
refine(Yj4O s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)tx world item Inner Hb eq_refl(eq_trans DomT DomM)(eq_trans ByteT ByteM)LiveS Reg Snap Tar Gt Fields Low KeyLo ltac:(lia)ltac:(lia)_).
exact Apart. }
split;[exact CatT|split;[|split;[exact LinkT|split]]].
- exists ht,world,item;split;[exact Ht|split;[exact Work|split;[exact WcT|split;[exact PlaceT|]]]].
intros b len Seg;destruct(Gap0 b len Seg)as[E|(L&_)];[left;exact E|right;split;[exact L|]].
intros h2 items Rep Rdy r In c q Sr.
assert(E:items=oldt).
{ refine(YuK t h2 ht bs _ items oldt Rep BlT Rdy _);intros z Z;exact(proj1(proj1 GrT z ltac:(apply in_or_app;left;exact Z))). }
subst items;exact(Apart ht oldt fresht Ht BlT TxRows GrT r ltac:(apply in_or_app;left;exact In)b len c q(or_intror Seg)Sr).
- intros hp dir' H Nm.
destruct WithinT as(hw&ps&rs&zs&Dt&_&_&_&_&_&Pieces&Ix&Ls).
pose proof(proj1 Dt)as Hw;unfold Yo in Hw,H,Ht;rewrite Hw in H,Ht;injection H as<-;injection Ht as ->.
pose proof(proj1(proj2 Dt))as N1;rewrite N1 in Nm;injection Nm as<-.
assert(Sub:forall b len,YcS(YhZ s)tx b len ->YcS(YhZ t)ht b len)by(intros b len(L&O);split;[lia|exact(Yj1l s t world item b len LiveS LiveT O)]).
exists ht,ps,rs,zs;split;[exact Dt|split;[intros b len Pc;exact(Sub b len(Pieces b len Pc))|split]].
+intros q Nq Rq b len Seg;exact(Sub b len(Ix q Nq Rq b len Seg)).
+intros ad R j;exact(YD6 t _ _ ad _ _ Sub(Ls ad R j)).
- intros b Nm w q Lq;destruct(live_cache_unique t world item w q LiveT Lq)as(<- & <-);refine(Buffer b _ world item LiveS).
change(FLOOKUP(globals t)YbC=Some(ValWord b))in Nm;change(FLOOKUP(globals s)YbC=Some(ValWord b)).
rewrite<-Nm;symmetry.
refine(eq_trans(Yar _ _(proj1 builder_key_checks)(ext,e)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out ExtAt))ltac:(vm_compute;reflexivity)_ _ Run)_).
exact(Yar _ _(proj1 builder_key_checks)(Qc2.fresh_tx_call,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Fresh).
Qed.
End Qcot.
Module Qcou.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv QfO Qm0 QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QcI QnF Qk4 Qep Qa3 Qq2 Qib Qdh Qgf QfM QbT QeE QCi QaYM Qc2w Qc2a Qc2T QaYd Qc2r Qc2Y Qc2W QaYY Qc2q Qc2s Qca Qax QqW QcHE QayA Qc2b QOh QdD QaZ QaX Qcz Qcoq QYz QRp Qrh QvP QeT QcTJ Qmm QcU1 Qls QcSf Qc2Z QGG Qahb Qc2X Qjg Qne QdQ QjR QpV QaNT Qp3 Qam Qcj Qcu Qad Qii QS3 Qcot Qc2c Qtt Q2Y.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation checked:=(Yi guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation sysbody:=unchecked.
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Example post_fork_keeps_nibble:keeps_key YaH Ys1 YC1=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj4U {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start checked s ->Ya s(strlit "target")ptr ->aligned 3 ptr/\forall p u,reached checked s p u ->exists nib,FLOOKUP(globals u)YaH=Some(ValWord nib) /\w2n nib+64<=w2n ptr.
Proof.
intros M Base Root Ptr.
destruct(YcRS true start s ptr(proj1 M)Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcRT true key Good)as Member.
assert(Target:FLOOKUP(globals s)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct(ProofBatch0111.Qc2s.YhT7 start s(proj1 M)Root)as(u&v&ret&last&At&Run&Gl&From&Code).
destruct(YdaK start u v key ret Member M Base At Run)as(p&nib&K&Nib&Al&Low&_).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Code((proj1(forallb_forall _ _))Keys key Member)From)),Gl,K in Target.
injection Target as<-;split;[exact Al|].
intros q w Path;exists nib;split;[|exact Low].
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Code post_fork_keeps_nibble(Yn _ _ _ _ _ _ From Path))),Gl;exact Nib.
Qed.
Theorem Yj4V input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->
(forall q,FLOOKUP(globals(YcC start))YaH=Some(ValWord q) ->w2n q+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->YR1 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YoA start s bo arr pl rows n bs cell ->YoA start t bo arr pl rows n bs cell/\forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros D start Out Site U P SpPl NibPl CellBs KeyLo Direct Visit Run Cut R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run);pose proof(YaE _ _ _ _ Visit).
destruct(YhT6 start s e lower bo arr pl rows n bs cell M Base U P ltac:(lia)Root Direct(proj1(proj1 R))CellBs)as(tx&log&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj4U start s target M Base Root Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Low).
exact(Yj4T input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell nib target
D Out Site U P SpPl NibPl CellBs KeyLo Tg Nib Low Al Direct Visit Run Cut R).
Qed.
Section Geometry.
Context(start:state 64 HostMemory.HostMemory)(bo arr pl rows n bs cell:word 64).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation R s:=(YoA start s bo arr pl rows n bs cell).
Local Abbreviation level s:=(forall hp,Yo s hp ->aligned 3 hp).
Lemma Yj4W s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yi guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run Cat.
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yo in H;rewrite H in Q;injection Q as<-.
destruct(YdU s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yj48 start s t bo arr pl rows n bs cell h(Yab h(n2w 8))M H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- exact KeyLo.
- exact D.
- exact B.
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
- exact Cat.
Qed.
Lemma Yj4X ready wrapper:mapped ready ->level ready ->follows_route YcwK YR0 ready YZw wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcxI YcxJ)ready YcxJ mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcxI,_)=(None,_) |- _=>apply YcxK in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YR2)ready YR2 wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yi guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(Yj4E start ready en bo arr pl rows n bs cell KeyLo M eq_refl Cat));pose proof(Yj4W en fin rv M eq_refl Al Run Se)as Last;eapply(Yj4E start fin _ bo arr pl rows n bs cell KeyLo(YQ _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition Yj4Y s lower:=forall e fin rv,YR1 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem Yj4Z s sys lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yj4Y s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhS5 s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhSI wrapper sys(YP _ _(proj1 Ms)_ _(YdJ _ _ _ _ _ Way))Last)as Exit.
pose proof(YaE _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::YcwK)
(Seq Qof.fresh_tx_call YcwJ)s YZw wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YR0)mid YR0 z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdJ _ _ _ _ _ Rest)as W.
pose proof(YaE _ _ _ _ W);pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YR1 s en)by(unfold YR1;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(Yj4E start fin ready bo arr pl rows n bs cell KeyLo Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(Yj4X ready wrapper Mr Level Rest Rc)as Wc;exact(Yj4E start wrapper sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _ Mr(YdJ _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Geometry.
Theorem Yj4a input ctxt s0 k entry t lower v bo arr pl rows n bs cell cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n bs+80<=w2n(YE bs) ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yj4Y start bo arr pl rows n bs cell entry lower ->
(forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Yvo en bo arr cap ->YoA start en bo arr pl rows n bs cell ->Yvo fin bo arr cap/\YoA start fin bo arr pl rows n bs cell) ->Yvo entry bo arr cap ->YoA start entry bo arr pl rows n bs cell ->Yvo t bo arr cap/\YoA start t bo arr pl rows n bs cell.
Proof.
intros D start KeyLo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YhSD entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdJ _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhT5 w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(Yn _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:YoA start en bo arr pl rows n bs cell).
{ exact(Yj4Z start bo arr pl rows n bs cell KeyLo entry en lower M(Yae _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhSF input ctxt s0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhRy input ctxt s0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Yvo en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye8J w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame)
(f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(Yj4E start fin t bo arr pl rows n bs cell KeyLo(YQ _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
End Qcou.
Module Qcov.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib.
Import Qc2m Qc2n Qdh Qc2o QaZJ Qgo.
Import QaYf Qq9 Qau Qc2S Qc2k Qc2g QaZL Qhh QaXz Qbc Qd7 Qc2l Qc2j.
Import Qaah.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QaZ QQ Qaa Qbz Qda Qfy Qf2 Qdg QeG Qbw Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2a Qc2b Qc2c Qca Qc2q Qc2w Qan Qcz QY QfR Qi3 QcG Qvi Q9w Qc2x Qob Qc2p QdD QaD Qcq QS3 QRp Qcou Qtt.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yi guestFn_process_checked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Definition Yj4b(p:prog 64):=match p with|DecCall v _ f _ _=>bool_decide(v=strlit "dep")&&bool_decide(f=strlit "alloc")
|If _(panLang.Call(Some(None,None))f _)panLang.Skip=>bool_decide(f=strlit "requests_append")
|_=>false end.
Example request_heap_writers:forallb(YaG Yj4b writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example request_heap_init:forallb(YaG Yj4b Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj4c {F}(start s:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Yj4b p=true ->reached QG.entry_call start p s ->forall hp,Yo s hp ->aligned 3 hp.
Proof.
intros M B Mark At hp H.
destruct(YB1 Yj4b request_heap_writers request_heap_init ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start s p M B Mark At)as(q&Hq&_&_&Al).
unfold Yo in H;rewrite H in Hq;injection Hq as<-;exact Al.
Qed.
Definition Yj4d {F}(s t:state 64 F)bo arr:=forall cap,Yvo s bo arr cap ->Yvo t bo arr cap.
Theorem Yj4e(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:let alloc:=DecCall(strlit "dep")One(strlit "alloc")[panLang.Const(n2w 8)]YhSu in
w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start alloc s ->reached alloc s sysbody sys ->YoA start s bo arr pl rows n bs cell ->exists t,reached alloc s YxD t/\reached YxD t sysbody sys/\
YoA start t bo arr pl rows n bs cell/\ Yj4d s t bo arr.
Proof.
intros alloc KeyLo Base M Site R Catalog;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YcxR BlockAllocate(strlit "dep")[panLang.Const(n2w 8)]YhSu s sys Ms eq_refl R)as(pc&ls&sh&value&fin&Ent&Body&At&Rest).
destruct Ent as(vs&Args&Look&Tick);change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms)in Look;change(YOw BlockAllocate)with(strlit "alloc")in Look;rewrite Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdU entry fin(n2w 8)(ValWord value)(proj1 Ms)eq_refl Body)as(hp&H&Grow&Hi&Eq&Mem&G)end;injection Eq as<-.
pose proof Catalog as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(old&key&log&owner&tab&Ptr&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yo s value)in H;unfold Yo in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
set(b:=set_var(strlit "dep")(ValWord value)(set_locals(locals s)fin))in*.
destruct(YhSv _ _ b sys Rest)as(A&R1).
destruct(YhSv _ _ _ sys R1)as(B&R2).
destruct(YhSv _ _ _ sys R2)as(C&R3).
lazymatch type of R3 with reached _ ?st _ _=>set(en:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site At)as E0;pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ E0 A)B)C)as E.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M E)).
assert(Inv:Yd4X s en value).
{ exists value,(n2w 0),(n2w 0),(Yab value(n2w 8)).
split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
destruct(YcxL en sys QaYf.request_loop YxD ltac:(discriminate)eq_refl Men R3)as(t&Run&Sub&Visit).
destruct(YhSs HostMemory.HostMemory s en t value Men Inv Run)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists t;split.
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ A(Yn _ _ _ _ _ _ B(Yn _ _ _ _ _ _ C Visit)))).
- split;[exact Sub|].
assert(Count:Yj4d s t bo arr).
{ intros limit(j&Small&State);exists j;split;[exact Small|].
apply(Yd4Y s t bo arr j value next H State Frame);[destruct Bounds;lia| |].
- rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
- rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
split;[|exact Count].
destruct Frame as(Globals&Keep).
assert(Top:Yo t next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 value)by exact(Yj4c start s alloc M Base ltac:(vm_compute;reflexivity)Site value H).
apply(Yj48 start s t bo arr pl rows n bs cell value next Ms H Top).
+destruct Bounds;lia.
+intros _;exact Alv.
+exact KeyLo.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
+intros a _ Below _;exact(Keep a Below).
+intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
+exact Catalog.
Qed.
Local Lemma through_request_decl(start:state 64 HostMemory.HostMemory)k sh expr q bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped start ->
(forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->YoA start s bo arr pl rows n bs cell ->exists t,reached q s YxD t/\reached YxD t sysbody sys/\
YoA start t bo arr pl rows n bs cell/\ Yj4d s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->YoA start s bo arr pl rows n bs cell ->exists t,reached(Dec k sh expr q)s YxD t/\reached YxD t sysbody sys/\
YoA start t bo arr pl rows n bs cell/\ Yj4d s t bo arr.
Proof.
intros KeyLo M Tail s sys At R Cat.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(Yj4E start s(set_var k val s)bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
Theorem Yj4f(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start Yh9 s ->reached Yh9 s sysbody sys ->YoA start s bo arr pl rows n bs cell ->exists t,reached Yh9 s YxD t/\reached YxD t sysbody sys/\
YoA start t bo arr pl rows n bs cell/\ Yj4d s t bo arr.
Proof.
intros KeyLo B M;revert s sys.
do 3(apply through_request_decl;[exact KeyLo|exact M|]).
intros s sys;apply(Yj4e start s sys bo arr pl rows n bs cell KeyLo B M).
Qed.
Section RequestSuffix.
Local Abbreviation F:=HostMemory.HostMemory.
Context(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog(s:state 64 F):= (YoA start s bo arr pl rows n bs cell).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis Base:base_addr start=n2w sourceBase.
Local Abbreviation counted s cap:=(Yvo s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;assert(M0:mapped s)by exact M;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(((_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_) &_) &_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
refine(Yj48 start s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold Yo;now rewrite G) (conj(N.le_refl _)(proj2 Range)) (fun A=>A)KeyLo A B _ _ Cat).
- intros a _ _ _;now rewrite W.
- intros nm _;now rewrite G.
Qed.
Theorem Yj4g:mapped start ->w2n pl+64<=w2n bo ->
(forall s sys,reached QG.entry_call start checked_body s ->reached checked_body s sysbody sys ->lower<=clock sys ->catalog s ->catalog sys) ->
(forall cap s t rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->catalog s ->counted t cap/\catalog t) ->forall s sys,reached QG.entry_call start YxD s ->reached YxD s sysbody sys ->lower<=clock sys ->counted s 0 ->catalog s ->catalog sys.
Proof.
intros M Earlier Inside Returned.
assert(Stable:forall s t cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->inv s cap ->inv t cap).
{ intros s t cap W G A B I z Wz Gz Az Bz;apply I;congruence. }
assert(Checked:forall cap key args q,cap<=4 ->YhSx start lower inv catalog cap q ->YhSx start lower inv catalog cap(DecCall key One(strlit "process_checked_system_transaction")args q)).
{ intros cap key args q Bound Tail.
apply(YhSz start lower inv Stable M catalog _ _ _ _ _ _[(strlit "target",One)]checked_body One).
- vm_compute;reflexivity.
- intros s sys At Reach Cut I;exact(Inside s sys At Reach Cut(proj2(use_inv s cap I))).
- intros s ls sh t rv e _ _ At Run Cut I;destruct(use_inv e cap I)as(C&V).
destruct(Returned cap e t rv Bound At Run Cut C V)as(Ct&Vt).
exact(put_inv t cap(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))Ct Vt).
- exact Tail. }
assert(Guard:forall cap g args,cap<8 ->YhSw start lower inv cap(cap+1)(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)).
{ intros cap g args Bound s t At Run Cut I;destruct(use_inv s cap I)as(C&V).
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(put_inv t(cap+1)(YQ _ _ _ _ Run Ms)).
- exact(YhSJ s t bo arr cap g args Ms Bound C Run).
- exact(Yj4H start s t bo arr pl rows n bs cell cap g args Ms Earlier BlockLow KeyLo Bound C(Yj4c start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run). }
assert(Tail:YhSx start lower inv catalog 0 YxD).
{ repeat first[eapply(YhSy start lower inv M catalog);[discriminate|reflexivity|apply Guard;lia|] |apply Checked;[lia|]].
apply(YhT0 start lower inv M catalog);reflexivity. }
intros s sys At Reach Cut C V;exact(Tail s sys At Reach Cut(put_inv s 0(path_mapped _ _ _ _ M At)C V)).
Qed.
End RequestSuffix.
Theorem Yj4h(start s sys:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)<=w2n bo ->base_addr start=n2w sourceBase ->mapped start ->w2n pl+64<=w2n bo ->
(forall e dest,reached QG.entry_call start checked_body e ->reached checked_body e sysbody dest ->lower<=clock dest ->YoA start e bo arr pl rows n bs cell ->YoA start dest bo arr pl rows n bs cell) ->
(forall cap e t rv,cap<=4 ->reached QG.entry_call start checked_body e ->evaluate(checked_body,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yvo e bo arr cap ->YoA start e bo arr pl rows n bs cell ->Yvo t bo arr cap/\YoA start t bo arr pl rows n bs cell) ->reached QG.entry_call start Yh9 s ->reached Yh9 s sysbody sys ->lower<=clock sys ->Yvo s bo arr 0 ->YoA start s bo arr pl rows n bs cell ->YoA start sys bo arr pl rows n bs cell.
Proof.
intros KeyLo BlockLow Base M Pl Inside Ret At Reach Cut C V.
destruct(Yj4f start s sys bo arr pl rows n bs cell KeyLo Base M At Reach V)as(t&To&Rest&Cat&Count).
exact(Yj4g start lower bo arr pl rows n bs cell KeyLo BlockLow Base M Pl Inside Ret t sys(Yn _ _ _ _ _ _ At To)Rest Cut(Count 0 C)Cat).
Qed.
 
Lemma Yj4i input ctxt s0 k s sys lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yh9 s ->reached Yh9 s sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n(YE bs) ->YbR s bo arr pl rows n bs cell ->w2n pl+64<=w2n bo/\w2n(YE bs)<=w2n bo.
Proof.
intros D start At Reach Cut U P KeyLo C.
split;[exact(YhT4 input ctxt s0 k s sys lower bo arr pl rows n bs cell D At Reach Cut U P C)|].
pose proof(proj1(proj1 C))as Bs.
pose proof C as(_& (idx&h&key0&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as Cs.
pose proof(YP _ _ Cs _ _ At)as Ce.
pose proof(Yn _ _ _ _ _ _ At Reach)as Root.
destruct(YczB input ctxt s0 k sys lower D Root Cut U P)as(key&out&owner&Sk&BoSys&KeyBo&BsSys&_).
destruct(Y6D start sys sysbody Cs eq_refl eq_refl Root)as(o&Out&Site).
destruct(Yo7 input ctxt s0 k o _ sys D Out Site)as(owner' &B&Key).
rewrite BsSys in B;injection B as<-;rewrite Sk in Key;injection Key as ->.
rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ Ce(eq_refl:keeps_key(strlit "bo")Yny Yh9=true)Reach)),Bo in BoSys.
rewrite(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init)_ _ _ _ Ce(eq_refl:keeps_key(strlit "bs")Ydm Yh9=true)Reach)),Bs in BsSys.
injection BoSys as<-;injection BsSys as<-;lia.
Qed.
 
Theorem Yj4j input ctxt s0 k entry dest lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yh9 entry ->reached Yh9 entry sysbody dest ->lower<=clock dest ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->
(forall nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
(forall cap checked en fin rv,cap<=4 ->reached QG.entry_call start checked_body checked ->reached checked_body checked sysbody en ->evaluate(sysbody,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Yvo en bo arr cap ->YoA start en bo arr pl rows n bs cell ->Yvo fin bo arr cap/\YoA start fin bo arr pl rows n bs cell) ->Yj entry bo 64=panSem.Word(n2w 0) ->YoA start entry bo arr pl rows n bs cell ->YoA start dest bo arr pl rows n bs cell.
Proof.
intros D start Root Reach Cut U P Sponge Order Cell KeyLo Ret Word C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(Yj4i input ctxt s0 k entry dest lower bo arr pl rows n bs cell D Root Reach Cut U P KeyLo(proj1(proj1 C)))as(Pl&Low).
assert(Ext:forall checked,reached QG.entry_call start checked_body checked ->Yj4Y start bo arr pl rows n bs cell checked lower).
{ intros checked At e fin rv Direct Visit Run Time Cc.
destruct(Y6D start checked checked_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl At)as(out&Out&Site).
exact(Yj4V input ctxt s0 k out checked e fin lower rv bo arr pl rows n bs cell
D Out Site U P Sponge Order Cell KeyLo Direct Visit Run Time Cc). }
apply(Yj4h start entry dest lower bo arr pl rows n bs cell KeyLo Low Base M Pl);try assumption.
- intros checked target At Site Time Table.
exact(Yj4Z start bo arr pl rows n bs cell KeyLo checked target lower M Base U P(Ext checked At)At Site Time Table).
- intros cap checked t rv Small At Eval Time Ct Table.
exact(Yj4a input ctxt s0 k checked t lower rv bo arr pl rows n bs cell cap D KeyLo At Eval Time U P(Ext checked At)(fun en fin v=>Ret cap checked en fin v Small At)Ct Table).
- exact(YhTG entry bo arr pl rows n bs cell(n2w 0) (proj1(proj1 C))Word).
Qed.
End Qcov.
Module Qcow.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QbW Qbf Qmw Qa0 QWS Qa1 QaE Qat Qon QGG QaYe QTk.
Section OutputLoop.
Variables bo arr idx:word 64.
End OutputLoop.
End Qcow.
Module Qcox.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qgi QaX Q7Z Qgz Qb2 QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV.
Import QPH Qru Qmr QaYe QbW QaX QaM Qai Qon QGG Qd7 Qq9 Qcow.
Section OutputHistory.
Variables bo arr:word 64.
Local Abbreviation preserved s:=(YIY s bo arr(n2w 0)).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
End OutputHistory.
End Qcox.
Module Qcoy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
 
Import QwI QiB Qcow Qcox QGG.
End Qcoy.
Module Qcoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import QiB Qcoy QwI Qcow Qb2 Qex QgV Qck QbN Qaq QZ Qan QdD Qcz QlU ProtectedGlobal Q4u Qag Qjg Qii.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Local Abbreviation cells3 pl cell:=(fun c:word 64=>c=cell \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w).
Import QcoQ Qb1N Qc2x Qc2b Qc2k.
Local Lemma Yj4k input ctxt s0 k u w sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yi1 u ->evaluate(Yi1,u)=(None,w) ->reached(Seq panLang.Skip request_site)w sysbody sys ->reached QG.entry_call start sysbody sys ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start At Run Path Root.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mw.
pose proof(Yar _ _(proj1 nibble_key_checked)(Yi1,u)C(eq_refl:keeps_key YaH Ys1 Yi1=true)_ _ Run)as First.
pose proof(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mw)
(eq_refl:keeps_key YaH Ys1(Seq panLang.Skip request_site)=true)Path))as Next.
exact(eq_trans(eq_sym First)(eq_trans(eq_sym Next)
(Ykk input ctxt s0 k sys sysbody sys D Root(reached_root _ _)))).
Qed.
End Qcoz.
Module Qcp0.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
 
Definition walk_state(start s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:=YoA start s bo arr pl rows n bs cell/\
YbR s bo arr pl rows n bs(pl+n2w 48)%w/\YbR s bo arr pl rows n bs(pl+n2w 56)%w.
Section Walk.
Variables(start:state 64 HostMemory.HostMemory)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation W s:=(walk_state start s bo arr pl rows n bs cell).
Theorem Yj4l s t hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->(aligned 3 top ->aligned 3 hp) ->memaddrs t=memaddrs s ->be t=be s ->Y62 s t hp bs ->
(forall k,List.In k(strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M H T Span Al Dom Byte Keep Keys(R&A&B).
assert(Names:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k In;apply Keys;right;right;exact In).
split;[exact(Yj48 start s t bo arr pl rows n bs cell hp top M H T Span Al KeyLo Dom Byte Keep Keys R)|split].
- exact(YeCR s t bo arr pl rows n bs _ hp top M H T Span Dom Byte Keep Names A).
- exact(YeCR s t bo arr pl rows n bs _ hp top M H T Span Dom Byte Keep Names B).
Qed.
Lemma Yj4m s:W s ->exists hp,Yo s hp/\w2n hp<=w2n Yz/\w2n bs+80<=w2n hp/\88<=w2n bs/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof.
intros(((Cat&_) &_) &_);pose proof Cat as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H;exists hp;split;[exact H|].
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(Min&_&Top).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
split;[lia|split;[lia|split;[lia|exact Bs]]].
Qed.
Lemma Yj4n s t:mapped s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(strlit "heap_ptr"::strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M Mem Dom Byte Keys C;destruct(Yj4m s C)as(hp&H&Lim&_).
refine(Yj4l s t hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ C).
- unfold Yo in*;rewrite(Keys(strlit "heap_ptr")(or_introl eq_refl));exact H.
- intros a _ _ _;now rewrite Mem.
- intros k In;exact(Keys k(or_intror In)).
Qed.
Lemma walk_frame s t:mapped s ->Yl t=Yl s ->W s ->W t.
Proof.
intros M E;refine(Yj4n s t M(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_).
intros k _;exact(f_equal(fun z=>FLOOKUP(globals z)k)E).
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YD QG.entry_call start lower.
Hypothesis Saved:YC QG.entry_call start lower.
End Walk.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
 
End Qcp0.
Module Qcp1.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qae Qad Qbb Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe Qaq QBD Q1K Q6b QarS Qoh Qzn QarT Q6Y Qdh QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB Qhz QatX Qca Qol Qcq Qato Qcp0 Qtt.
Open Scope N_scope.
Import Qcoo.
 
Theorem Yj4o(start s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n arr ->YoA start s bo arr pl rows n bs cell ->walk_state start s bo arr pl rows n bs cell.
Proof.
intros Gap R;split;[exact R|].
pose proof(proj1(proj1 R))as C;pose proof(proj1 C)as(_&Low&High&_).
pose proof(w2n_lt bs)as Top.
split;refine(Yj45 s bo arr pl rows n bs cell _ _ _ C);rewrite(Yq pl)by lia;lia.
Qed.
End Qcp1.
Module Qu2.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh.
Import Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
 
Definition count_state(start s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:=YoA start s bo arr pl rows n bs cell/\Yj s bo 64=panSem.Word(n2w 0).
Section Walk.
Variables(start:state 64 HostMemory.HostMemory)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64).
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell).
Theorem Yj4p s t hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->(aligned 3 top ->aligned 3 hp) ->memaddrs t=memaddrs s ->be t=be s ->Y62 s t hp bs ->
(forall k,List.In k(strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M H T Span Al Dom Byte Keep Keys(R&A).
split;[exact(Yj48 start s t bo arr pl rows n bs cell hp top M H T Span Al KeyLo Dom Byte Keep Keys R)|].
pose proof(proj1(proj1 R))as(_& (idx&Journal) &_).
destruct Journal as(h&key&log&owner&tab&Ptr&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof H as H1;unfold Yo in H1;rewrite H1 in Alloc;injection Alloc as<-.
assert(Gap:w2n bo+88<=w2n arr)by(pose proof(proj1(proj1 R))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);exact G2).
pose proof(w2n_lt hp)as Fit.
unfold Yj in*;rewrite Keep;[exact A|..];rewrite Yq by lia;lia.
Qed.
Lemma Yj4q s:W s ->exists hp,Yo s hp/\w2n hp<=w2n Yz/\w2n bs+80<=w2n hp/\88<=w2n bs/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof.
intros(((Cat&_) &_) &_);pose proof Cat as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H;exists hp;split;[exact H|].
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(Min&_&Top).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
split;[lia|split;[lia|split;[lia|exact Bs]]].
Qed.
Lemma Yj4r s t:mapped s ->memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(strlit "heap_ptr"::strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->W s ->W t.
Proof.
intros M Mem Dom Byte Keys C;destruct(Yj4q s C)as(hp&H&Lim&_).
refine(Yj4p s t hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ C).
- unfold Yo in*;rewrite(Keys(strlit "heap_ptr")(or_introl eq_refl));exact H.
- intros a _ _ _;now rewrite Mem.
- intros k In;exact(Keys k(or_intror In)).
Qed.
Lemma count_frame s t:mapped s ->Yl t=Yl s ->W s ->W t.
Proof.
intros M E;refine(Yj4r s t M(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_).
intros k _;exact(f_equal(fun z=>FLOOKUP(globals z)k)E).
Qed.
Lemma Yj4s s t:mapped s ->evaluate(YNq,s)=(None,t) ->W s ->W t.
Proof.
intros M Run.
change YNq with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
refine(Yj4r s(set_global(strlit "bal_index")v s)M eq_refl eq_refl eq_refl _).
assert(No:~List.In(strlit "bal_index")(strlit "heap_ptr"::strlit "ws"::Yag true::YhC))by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
Qed.
Lemma Yj4t s t:mapped s ->evaluate(Ys8,s)=(None,t) ->W s ->W t.
Proof.
intros M Run C;destruct(Yj4q s C)as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yi guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YXs en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s)by(apply(proj1(Effects bs ltac:(left;lia)))).
refine(Yj4p s(set_locals(locals s)last)hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ C).
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact H.
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YD QG.entry_call start lower.
Hypothesis Saved:YC QG.entry_call start lower.
Example count_fresh_keeps_ws:keeps_key(strlit "ws")Ynm Qc2.fresh_tx_call=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj4u s t:lower<=clock t ->reached QG.entry_call start Qc2.fresh_tx_call s ->evaluate(Qc2.fresh_tx_call,s)=(None,t) ->W s ->W t.
Proof.
intros Cut At Run.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YtW start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&Ts&_&Dom&Byte&Keep).
destruct(YNM start s t Mapped Base At Run)as(owner&top&_&_&Tx&Ptr&_&Range&_).
rewrite Ts in Tx;injection Tx as<-.
destruct(fresh_tx_site_heap start s Qc2.fresh_tx_call Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yo in H,Hq;rewrite H in Hq;injection Hq as<-.
pose proof(path_mapped _ _ _ _ Mapped At)as Ms.
refine(Yj4p s t hp top Ms H Ptr ltac:(lia)(fun _=>Al)Dom Byte _ _).
- intros a L E _;exact(Keep a L E).
- intros key[<-|[<-|In]].
+exact(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(Qc2.fresh_tx_call,s)(proj1 Ms)count_fresh_keeps_ws _ _ Run).
+exact(Yar _ _(YVe true)(Qc2.fresh_tx_call,s)(proj1 Ms)(proj1 Yj4R)_ _ Run).
+pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yar _ _ C(Qc2.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
Example count_decoder_writers:forallb(YaG YcrD writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj4v s t v:lower<=clock t ->reached QG.entry_call start Ynh s ->evaluate(Ynh,s)=(Some(panSem.Return v),t) ->W s ->W t.
Proof.
intros Cut At Run C;destruct(Yj4q s C)as(hp&H&Lim&Room&Low&_).
pose proof(path_mapped _ _ _ _ Mapped At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YB1 YcrD count_decoder_writers decoder_entry_after_entry eq_refl eq_refl eq_refl
start s Ynh Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yo in Hq;pose proof H as H1;unfold Yo in H1;rewrite H1 in Hq;injection Hq as<-.
destruct(YeCP start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(top&Ptr&Grow&Limit&Words&Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yj4p s t hp top Ms H Ptr(conj Grow Limit)(fun _=>Al)Dom Byte _ _ C).
- intros a L E _;exact(Words a L E).
- intros key[<-|[<-|In]];[|exact(Yar _ _(YVe true)(Ynh,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)|exact(Keys key In)].
exact(Yar(strlit "ws")Ynm(proj1 decoder_keeps_ws)(Ynh,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run).
Qed.
Theorem Yj4w s t:
(forall en last v,reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->lower<=clock last ->W en ->W last) ->reached QG.entry_call start Yek s ->evaluate(Yek,s)=(None,t) ->lower<=clock t ->W s ->W t.
Proof.
intros Tx At Run Cut C.
set(inv:=fun u:state 64 HostMemory.HostMemory=>mapped u/\W u).
assert(Frame:forall u v,Yl v=Yl u ->inv u ->inv v).
{ intros u v Eq(Mu&Cu);split;[change(mapped(Yl v));now rewrite Eq|exact(count_frame u v Mu Eq Cu)]. }
assert(Decode:forall u v ret,reached QG.entry_call start Ynh u ->evaluate(Ynh,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(Yj4v u v ret Time Site Eval Cu)]. }
assert(Body:forall u v ret,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time Cu)]. }
exact(proj2(YeCM inv Frame start lower Decode Body s t Mapped At Run Cut(conj(path_mapped _ _ _ _ Mapped At)C))).
Qed.
End Walk.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
 
Theorem Yj4x input ctxt s0 k s sys lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n(YE bs) ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n bo ->
(exists nib,FLOOKUP(globals(YcC start))YaH=Some(ValWord nib) /\w2n nib+64<=w2n cell/\w2n nib+64<=w2n pl) ->
(forall en last v,reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->count_state start last bo arr pl rows n bs cell) ->lower<=clock sys ->reached QG.entry_call start YhQ s ->reached YhQ s sysbody sys ->Ya s(strlit "pl")pl ->count_state start s bo arr pl rows n bs cell ->exists w,reached QG.entry_call start request_site w/\reached request_site w sysbody sys/\
count_state start w bo arr pl rows n bs cell.
Proof.
intros D start U P KeyLo CSp CellBs SpPl BlockLow Nib Tx Cut At R PlS Cat.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcxL s sys panLang.Skip _ ltac:(discriminate)eq_refl Ms R)as(u0&SkipRun&Ru&Au).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
pose proof(Yn _ _ _ _ _ _ At Au)as Root1.
destruct(YcxL s sys Qc2.fresh_tx_call(Seq Ys8 Yzw)ltac:(discriminate)eq_refl Ms Ru)as(v&Fresh&Rv&Av).
pose proof(Yn _ _ _ _ _ _ Root1 Av)as Root2.
assert(FreshAt:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(Yj4u start bo arr pl rows n bs cell BlockLow KeyLo lower M B U P s v ltac:(pose proof(YaE _ _ _ _ Rv);lia)FreshAt Fresh Cat)as Cv.
assert(PlV:Ya v(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(Qc2.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))PlS). }
destruct(YcxL v sys Ys8 Yzw ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Root2)Rv)as(t&Anc&Rt&Last).
pose proof(Yj4t start bo arr pl rows n bs cell BlockLow KeyLo v t(path_mapped _ _ _ _ M Root2)Anc Cv)as Ct.
assert(PlT:Ya t(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(Ys8,v)eq_refl _ _ Anc(or_introl eq_refl))PlV). }
pose proof(Yn _ _ _ _ _ _ Root2 Last)as Root.
destruct(Ya2 _ _ _ _ Rt)as[(Bad&_)|(p&u1&E&N)];[discriminate Bad|].
change(Yzw)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yek Yfu)))in E.
inversion E;subst.
destruct(Ya2 _ _ _ _ N)as[(Bad&_)|(q&w0&E2&Next)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next with reached _ ?st _ _=>set(en:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yek Yfu)en)by(eapply reached_child;[eapply reached_child;[exact Root|exact E]|exact E2]).
assert(PlE:Ya en(strlit "pl")pl)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact PlT).
pose proof(count_frame start bo arr pl rows n bs cell BlockLow KeyLo t en(path_mapped _ _ _ _ M Root)eq_refl Ct)as Cen.
destruct(YcxL en sys Yek Yfu ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M LoopAt)Next)as(fin&Run&Rest&Visit).
assert(Loop:reached QG.entry_call start Yek en)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ LoopAt Visit)as RootF.
pose proof(Yj4w start bo arr pl rows n bs cell BlockLow KeyLo lower M B U P en fin Tx Loop Run
ltac:(pose proof(YaE _ _ _ _ Rest);lia)Cen)as Cfin.
assert(PlF:Ya fin(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(Yek,en)eq_refl _ _ Run(or_introl eq_refl))PlE). }
set(wsite:=Seq Yi1(Seq panLang.Skip request_site)).
destruct(YcxL fin sys YNq(Seq panLang.Skip wsite)ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M RootF)Rest)as(u&SetIndex&Ru' &Au').
pose proof(Yj4s start bo arr pl rows n bs cell BlockLow KeyLo fin u(path_mapped _ _ _ _ M RootF)SetIndex Cfin)as Cu.
assert(PlU:Ya u(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(YNq,fin)eq_refl _ _ SetIndex(or_introl eq_refl))PlF). }
pose proof(Yn _ _ _ _ _ _ RootF Au')as Uroot.
destruct(YcxL u sys panLang.Skip wsite ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Uroot)Ru')as(v1&Sk&Rv1&Av1);rewrite evaluate_eqn in Sk;injection Sk as<-.
pose proof(Yn _ _ _ _ _ _ Uroot Av1)as Vroot.
destruct(YcxL u sys Yi1(Seq panLang.Skip request_site)ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Vroot)Rv1)as(w&Withdraw&Rw&Aw).
assert(Wroot:reached QG.entry_call start Yi1 u)by(eapply reached_child;[exact Vroot|apply seq_left_run]).
destruct Nib as(nibu&Nib0&NibC&NibPl).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nibu))by(rewrite(Qcoz.Yj4k input ctxt s0 k u w sys D Wroot Withdraw Rw(Yn _ _ _ _ _ _ At R));exact Nib0).
destruct Cu as(StateU&ZeroU).
assert(Arr:w2n bs+80<=w2n arr)by(pose proof(proj1(proj1 StateU))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia).
destruct(Yj4o start u bo arr pl rows n bs cell Arr StateU)as(_&Cat48&Cat56).
destruct(Yj49 input ctxt s0 k u w lower bo arr pl rows n bs cell nibu D U P Wroot Withdraw
ltac:(pose proof(YaE _ _ _ _ Rw);lia)PlU CSp CellBs Nu Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56 StateU)as(Cw&Count&_).
pose proof(Yn _ _ _ _ _ _ Vroot Aw)as TailRoot.
destruct(YcxL w sys panLang.Skip request_site ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M TailRoot)Rw)as(x&Sk&Rx&Ax);rewrite evaluate_eqn in Sk;injection Sk as<-.
exists w;split;[eapply Yn;[exact TailRoot|exact Ax]|split;[exact Rx|exact(conj Cw(eq_trans Count ZeroU))]].
Qed.
 
Lemma Yj4y(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped s ->reached request_site s sysbody sys ->count_state start s bo arr pl rows n bs cell ->exists en,reached request_site s Yh9 en/\reached Yh9 en sysbody sys/\count_state start en bo arr pl rows n bs cell.
Proof.
intros KeyLo M R(Cat&Z);destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq YAD YyI)in E;inversion E;subst.
- destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold YAD in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "process_general_purpose_requests")=Some([],(Yh9,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact In]|].
split;[exact Rest|split;[|exact Z]].
exact(Yj4E start u(set_locals ls(dec_clock u))bo arr pl rows n bs cell KeyLo M eq_refl Cat).
- pose proof(YaU _ _(proj1 header_excludes_system)YyI _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E)))eq_refl Next)as Bad;discriminate Bad.
Qed.
End Qu2.
Module Qcp2.
 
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QGO Qan Qcd QfE QCh Qld Qqp QaKo QaTp QaH9 QaVB QjC QdK QaVg Qa7 QUe Qac Q8D Qqj Qaww QaVh QqW QahX QdD.
Local Opaque evaluate Yh.
Example startup_excludes_target:List.forallb(YaG YuO Y1E)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example writers_exclude_target:List.forallb(YaG YuO writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj4z {F} b(s u:state 64 F)p:code s=Yh ->YuO p=true ->reached(Seq Ybea b)s p u ->exists t,evaluate(Ybea,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _ startup_excludes_target Ybea _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem Yj50 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->YuO p=true ->reached QG.entry_call start p u ->exists ws,Yo(YcC start)ws/\FLOOKUP(globals u)Yhy=Some(ValWord ws) /\YaJ(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
assert(Early:List.forallb(YaG YuO YGR)(functions guestAst)=true)by(vm_compute;reflexivity).
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YRR Yf3 _ entry u p Mark Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YRR Ymr _ a u p Mark Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YRR YmX _ b u p Mark Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YRR mpt_ssz_start _ c u p Mark Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YRR YCX _ d u p Mark Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
pose proof(YQ _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybea after_workspace)e p u)in T5.
destruct(Yj4z _ e u p(proj1 Me)Mark T5)as(f&Init&T6).
assert(Before:evaluate(YY4,a)=(None,e))by(unfold YY4;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybee _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),(Ybef Yf3 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybec e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YQ _ _ _ _ Init Me)as Mf.
refine(Ynf after_workspace f(w2n ws+640)(proj1 Mf)_ YuO ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Theorem Yj51 {F}(s t u:state 64 F)p:mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->reached YEj t p u ->YuO p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL7 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yal _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ynf YEj t(w2n key+128)Ct _ YuO writers_exclude_target Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:
(forall b:prog 64,YuO(Seq p b)=false) ->code e=Yh ->excludes_site YuO Y1E p=true ->YuO target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Off C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(YaU _ _ startup_excludes_target _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YuO Y1E a&&arena_check Yy6 a)xs=true ->List.Forall(fun a=>forall b:prog 64,YuO(Seq a b)=false)xs ->mapped e ->Y8 e ->YuO p=true ->reached(YPS xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YSp e(List.app xs[YQK])))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check Offs M A Mark Path.
- destruct(target_action_before YQK YEj e u p ltac:(intros;reflexivity)(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(Yj51 e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- inversion Offs as[|? ? OffA OffRest];subst;cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(target_action_before a(YPS rest)e u p OffA(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest OffRest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yj52 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YuO p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5I start))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(target_action_before Yf3 _ en u p ltac:(intros;reflexivity)(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(target_spine_install Y7M mid u p ltac:(vm_compute;reflexivity)ltac:(unfold Y7M;cbn[List.map];repeat constructor;intros;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5I,YSp;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qcp2.
Module Qcp3.
 
Import QuA.
Import Base Classical.
Import words.
Import panSem.
Import QdX QB0 QhQ.
Open Scope N_scope.
Lemma low_spot_up {F}(start:state 64 F)(a b:word 64):YdN start a ->w2n a<=w2n b ->YdN start b.
Proof.
intros(Spg&Nib&Key&Dig)Le;split;[lia|split;[|split]].
- intros nib H;specialize(Nib nib H);lia.
- intros kb H;specialize(Key kb H);lia.
- intros dg H;specialize(Dig dg H);lia.
Qed.
End Qcp3.
Module Qcp4.
 
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qii Qjg.
Import Ast.
Import SourceSemantics.
Import QpV QdK QB0 QhQ Qcp2 QuA Qcp3 Qahn QaRX Qp3 Qaj QG QaVh QjC QlU Qahb QdD.
Theorem Yj53 {F}(start s t:state 64 F)key ret:List.In key Yt8 ->mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\YLV start ptr/\YhA start ptr.
Proof.
intros Member M B Zero At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcRE key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcRB _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:YuO(Seq(Yls key 24)(YcRD key))=true)by(unfold YuO;apply existsb_exists;exists key;auto).
destruct(Yj50 start u _ M B Zero Chosen Reach)as(ws&Ws&_&dbase&DH&DLo&_).
destruct(Yj52 start u _ M B Chosen Reach)as(kb&_&_&Kb&_&kbase&KH&KLo&_).
unfold Yo in H;rewrite H in DH,KH;injection DH as<-;injection KH as<-.
destruct(YaD(Yls key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ysx u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YQ _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yab hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yar _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|split].
- intros other Other0;rewrite Kb in Other0;injection Other0 as<-;exact KLo.
- intros other Other0;unfold Yo in Ws,Other0;rewrite Ws in Other0;injection Other0 as<-;exact DLo.
Qed.
 
Theorem Yj54 input ctxt s0 k sys target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")target ->YdN start target.
Proof.
intros D start Site Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae guestAst _ s0 D:base_addr start=_)as Base.
destruct(YcRU start sys target(proj1 M)Site Name)as(key&Member&Global).
destruct(YcbP start sys(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Yj53 start u v key ret Member M Base(YGW _ _ D)At Run)as(p&Ptr&Key&Digits).
destruct(YdaK start u v key ret Member M Base At Run)as(q&nib&Q&Nib&_&NLo&SLo).
rewrite Ptr in Q;injection Q as<-.
assert(Origin:FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Ykk input ctxt s0 k sys _ sys D Site(reached_root _ _)))_).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)YC1 last _ sys Cl ltac:(vm_compute;reflexivity)From)),(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals last=globals v);exact Nib. }
assert(Same:p=target).
{ destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key Member)From)),(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals last=globals v),Ptr in Global;now injection Global. }
subst p.
refine(conj SLo(conj _(conj Key Digits))).
intros other Fetch;rewrite Origin in Fetch;injection Fetch as<-;exact NLo.
Qed.
End Qcp4.
Module Qcp5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qqj QcJ Qrj Qrh QaS Qf4 ProtectedGlobal Qdk QyO.
Import Qab Qaa QaNS QaCo Qvi QcG QfR Qcd QaKT Qav Qi3 Qe8 QqW QahX QahY Qcz Qan Qa2.
Import alignment.
Import Qii Qjg.
Import Ast.
Import SourceSemantics.
Import QpV QdK QB0 QhQ Qcp2 QuA Qcp3 Qahn QaRX Qp3 Qaj QG QaVh QjC QlU Qahb QdD Qcp4 QPP QgK.
 
Definition Yj55(f:mlstring):bool:=bool_decide(f=strlit "addr_from_words")||bool_decide(f=strlit "st_be32")||bool_decide(f=strlit "st_be64")||bool_decide(f=strlit "bswap64").
Fixpoint address_chain(ks:list mlstring)(p:prog 64):Prop:=match ks with|[]=>True|k::rest=>exists a tail,p=Seq(Yls k 24)(Seq a tail) /\falls_through a=true/\
keeps_key(strlit "heap_ptr")Yj55 a=true/\forallb(entry_ok k YEi)(functions guestAst)=true/\
keeps_key k YEi(Seq a tail)=true/\k<>strlit "heap_ptr" /\address_chain rest tail end.
Example address_writer_keeps_heap:forallb(entry_ok(strlit "heap_ptr")Yj55)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj56:address_chain Yt8(Seq(Yls(strlit "beacon_roots_address")24)(YcRD(strlit "beacon_roots_address"))).
Proof.
remember(YcRD(strlit "beacon_roots_address"))as body eqn:B;vm_compute in B;subst body.
unfold Yt8;cbn[List.map address_chain].
repeat match goal with|- exists _ _,_=>do 2 eexists;split;[reflexivity|split;[reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[discriminate|]]]]]]end;exact Logic.I.
Qed.
Lemma Yj57(h:word 64):aligned 3 h ->w2n h<=w2n Yz ->w2n(Yab h(n2w 24))=w2n h+24.
Proof.
intros A H;apply aligned_iff in A;change(w2n h mod 8=0)in A;change(w2n Yz)with 2952790016 in H.
change(n2w 24:word 64)with(n2w(8*3):word 64).
rewrite(YcPm h 3 A ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
Qed.
Lemma Yj58 {F} ks:forall p(u t:state 64 F)h ret,address_chain ks p ->code u=Yh ->FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord h) ->aligned 3 h ->w2n h<=w2n Yz ->evaluate(p,u)=(Some(panSem.Return ret),t) ->forall k,List.In k ks ->exists q:word 64,FLOOKUP(globals t)k=Some(ValWord q) /\w2n h<=w2n q/\w2n q+24<=w2n h+24*N.of_nat(List.length ks).
Proof.
induction ks as[|k0 ks IH];intros p u t h ret Chain C Hp Al Hi Run k In;[destruct In|].
destruct Chain as(a&tail& -> &Fall&HeapK&Stable&Keep&Ne&Rest).
destruct(YaD(Yls k0 24)_ _ _ _ eq_refl Run)as(v&Alloc&Tail).
destruct(Ysx u v k0 24 h C Hp Hi eq_refl Alloc)as(_&Limit&Al2&G).
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
pose proof(Yj57 h Al Hi)as Next.
assert(Len:N.of_nat(List.length(k0::ks))=1+N.of_nat(List.length ks))by(cbn[List.length];lia).
destruct In as[<-|In].
- exists h;split;[|rewrite Len;lia].
rewrite(Yar _ _ Stable(_,v)Cv Keep _ _ Tail);cbn[snd];rewrite G,FLOOKUP_UPDATE;destruct(decide(k0=k0));congruence.
- destruct(YaD _ _ _ _ _ Fall Tail)as(w&Init&After).
assert(Hw:FLOOKUP(globals w)(strlit "heap_ptr")=Some(ValWord(Yab h(n2w 24)))).
{ rewrite(Yar _ _ address_writer_keeps_heap(_,v)Cv HeapK _ _ Init);cbn[snd];rewrite G,!FLOOKUP_UPDATE.
destruct(decide(k0=strlit "heap_ptr"));[contradiction|];destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));congruence. }
destruct(IH tail w t _ ret Rest(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cv)Hw Al2 Limit After k In)as(q&Q&Lo&Up).
exists q;split;[exact Q|rewrite Len;lia].
Qed.
Theorem Yj59 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YAu s ->evaluate(YAu,s)=(Some(panSem.Return ret),t) ->exists h:word 64,forall key,List.In key Yt8 ->exists q:word 64,FLOOKUP(globals t)key=Some(ValWord q) /\w2n h<=w2n q/\w2n q+24<=w2n h+144.
Proof.
intros M B At Run;set(first:=strlit "beacon_roots_address").
assert(Member:List.In first Yt8)by(left;reflexivity).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations first Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &_) &_) &_) &_) &Mark).
destruct(YcRB _ _ _(YcRE first Member)_ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YrC _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YB1(YcRC first)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(h&H&_&Hi&Al).
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists h;intros key In;rewrite Eq.
exact(Yj58 Yt8 _ u last h ret Yj56(proj1(path_mapped _ _ _ _ M Reach))H Al Hi Body key In).
Qed.
Theorem Yj5A input ctxt s0 k sys k1 k2 p1 p2:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->List.In k1 Yt8 ->FLOOKUP(globals sys)k1=Some(ValWord p1) ->List.In k2 Yt8 ->FLOOKUP(globals sys)k2=Some(ValWord p2) ->w2n p1+24<=w2n p2+144.
Proof.
intros D start Site I1 B1 I2 B2.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YcbP start sys(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Yj59 start u v ret M(Yae guestAst _ s0 D)At Run)as(h&All).
assert(Same:forall key p,List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord p) ->w2n h<=w2n p/\w2n p+24<=w2n h+144).
{ intros key p Member Global;destruct(All key Member)as(q&Q&Bounds).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key Member)From)),(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals last=globals v),Q in Global.
injection Global as<-;exact Bounds. }
pose proof(Same k1 p1 I1 B1);pose proof(Same k2 p2 I2 B2);lia.
Qed.
End Qcp5.
Module Qcp6.
 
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaYk QhQ QaVh QjC Qai1.
Theorem Yj5B input ctxt s0 k d c p u addr base buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->Yo d base ->w2n addr+8<=w2n base ->FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord buf) ->w2n buf+32<=w2n addr ->
(forall out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+40<=w2n addr) ->exists si pl fin key b,memory b addr=memory c addr/\w2n addr+40<=w2n si/\YhA start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Ycxp(memory b)pl/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n addr) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark Hbase AddrHi Buf AddrLo Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base0&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
unfold Yo in Hbase,Hp;rewrite Hbase in Hp;injection Hp as<-.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
pose proof Hbase as Hp;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
rewrite Buf in Sc;injection Sc as<-.
exists si,pl,fin,key,b;split;[rewrite MemB,Saved by lia;reflexivity|split;[lia|]];split.
{ intros ws Hw;destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(Ycxr input ctxt s0 k d c base D At Dec Hp)as Slice;apply(Ycxs(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|exact(Order out Init)].
+destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
End Qcp6.
Module Qcp7.
 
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVi QaVm QaVl QaW4 QaW5 QaW6 QfC Qa7 QaNI QaYk QhQ QaYl Qaa QahW Qaho Qahy QeL Qfy QaT Qahz Qai0 Qai1 Q8u QgD.
Local Abbreviation sys:=(Yi guestFn_process_unchecked_system_transaction).
Import Qai2 Qcp6.
Theorem Yj5C input ctxt s0 k s ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->exists u si pl(fin bs:word 64),reached QG.entry_call start Yeo u/\reached Yeo u sys s/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\
memory u si=Word pl/\w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\
YaJ(w2n fin)(globals u) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ w2n fin<=w2n bs/\(forall hdr,YxL start hdr ptr) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory u ptr ->YQ0 probe ptr).
Proof.
intros D start Site Target;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ydag start s ptr M(Qav.Yae _ _ _ D)Site Target)as(Sp&Ordered&HashOrder).
destruct(Ydas input ctxt s0 k s ptr D Site Target)as(d&c&base&buf&Hp&Before&Buf&Below&At&Run&AfterDecode&Test).
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mc.
destruct system_entry_after_state_init as(Closed&_&Bad).
destruct decoded_path_to_initialized_tail as(Safe&Unique).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 Mc)Safe Bad AfterDecode)as(q&u&Mk&Suffix&From).
pose proof(Yc4 Yd4 YnP c u q(proj1 Mc)Suffix Mk)as Member;rewrite Unique in Member;destruct Member as[<-|[]].
destruct(Yj5B input ctxt s0 k d c _ u ptr base buf D At Run Suffix Mk Hp Before Buf Below HashOrder)as(si&pl&fin&key&b&Old&PtrSi&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ydat v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a ltac:(lia)ltac:(lia)B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Ydau db u si n m(w2n ptr)_ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycxv z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n ptr<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by(assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia);rewrite Kz by lia;apply Slots;lia. }
pose proof(YdaD start d c(proj1 M)At Run)as Rc.
exists u,si,pl,fin,bs;split;[exact(Yn _ _ _ _ _ _ Rc Suffix)|];split;[exact From|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]]]].
split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact Size|split;[exact Fl|split;[exact Bstate|split;[exact Bfloor|split;[exact Ordered|]]]]]]]].
intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq,Keep by lia;exact Old.
Qed.
End Qcp7.
Module Qcp8.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaX4 QaV6 QaX6 Qfj Qa7 QaX5 QhQ QdD QaYk QaYm Qai2 Q8u Qai3 Qcp6 Qcp7.
Theorem Yj5D input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists h hdr si pl key bs arr n,w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\(forall hdr,YxL start hdr ptr) /\(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory h ptr ->YQ0 probe ptr) /\reached QG.entry_call start YxO h/\
reached YxO h(Yi guestFn_process_unchecked_system_transaction)sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\YcA h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxp(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoF h arr hdr n.
Proof.
intros D start Root Target;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yj5C input ctxt s0 k sys ptr D Root Target)as(st&si0&pl0&cap0&bs0&Reach&From&Si0&Pl0&_&Sp&PtrSi&_&_&_&_&_&Ordered&Test).
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpx input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycq9 st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
unfold Ya in Si0;rewrite Si in Si0;injection Si0 as<-.
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Sp|split;[exact PtrSi|split;[exact Ordered|split;[intros q probe At Eq;apply(Test q probe At);now rewrite Eq,Mem|]]]];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqk st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq5 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qcp8.
Module Qcp9.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhQ QaYn QaZ0 QaYk QaYo QaZ1 QfA Qaz Qai3 Q8u Qai4 Qcp6 Qcp7 Qcp8.
Theorem Yj5E input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yj5D input ctxt s0 k sys ptr D Root Target)as(h&hp&si&pl&key&bs&arr&n&Sp&PtrSi&Ordered&Test&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(YcyR input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yo in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yi guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 header_excludes_system)Yf6(set_locals ls(dec_clock h)) (Yi guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf6,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(At:reached QG.entry_call start Yf6 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
destruct(memory h ptr)as[first]eqn:A;destruct(memory h(ptr+n2w 8)%w)as[second]eqn:B.
pose proof(proj1(YcyO input ctxt s0 k entry fin hp si pl arr n ret lower ptr first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])Sp ltac:(lia) (Ordered hp)Prior Saved Run ltac:(lia)))as Held.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)).
exists out,si,pl,bs,hp;split;[exact(YcqT entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|split;[exact(YcqS input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|]];split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[unfold out,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[exact Sp|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[|]]]]]]].
+change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yf6,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs.
+intros q probe Visit Eq;apply(Test q probe Visit);rewrite Eq;exact Held.
Qed.
End Qcp9.
Module QcpA.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QaZ2 QhQ QaYk Qai4 Q8u Qai5 Qcp6 Qcp7 Qcp8 Qcp9.
Theorem Yj5F input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),Y8 out/\YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yna out/\reached Yna out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yj5E input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(out&si&pl&bs&hdr&Floor&Tab&At&End&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yp5)out(Yi guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycq7 panLang.Skip Yp5 out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcsZ start out sys hdr lower M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(Ycsc start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yal _ _(proj1 block_pointer_after_init)Yna last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,si,pl,bs,hdr;split;[exact Al|];split;[exact Fl|split;[exact Tl|split;[exact Reach|split;[exact Tail|]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bend|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kl,Kv;try reflexivity;lia.
Qed.
End QcpA.
Module QcpB.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK Qay QjC QaZ3 QaZ4 QaXy QhQ QfA Qaz Qai5 Qai8 Q8u Qai9 Qcp6 Qcp7 Qcp8 Qcp9 QcpA.
Theorem Yj5G input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yow out/\reached Yow out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yj5F input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (hp&fp&sp&P&O) & (floor&Heap&Low&High) &T&Visit&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&B&Test).
rewrite(proj1 P)in Heap;injection Heap as<-.
pose proof(Ydb4 start sys ptr M(Yae _ _ _ D) (YGW _ _ D)Root Target)as Digit.
destruct(YcyX start s Yna M(Yae _ _ _ D) (YGW _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsp start s M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJ2 Yow)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _(proj1 header_excludes_system)YJ2 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJ2,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start Yxn en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Normal)]]. }
assert(Writes:Ycsk en ws)by(exact(Ycum start en ws M At W)).
destruct(Ycsl en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(Ycsm en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),si,pl,bs,hdr;split;[exact Floor|split;[exact Tout|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
split;[exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split]]]]]].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yar _ _(proj1 block_pointer_after_init)(Yxn,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QcpB.
Module QcpC.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qau Qag Qdk QnP Qf4 QcX QaZ3 QaZ5 Qfj QfA Qaz Qai9 Q8u QaiA Qcp6 Qcp7 Qcp8 Qcp9 QcpA QcpB.
Theorem Yj5H input ctxt s0 k sys lower ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists out(si pl bs hp:word 64),YaJ(w2n hp)(globals out) /\YcA out hp/\reached QG.entry_call start Yzb out/\reached Yzb out(Yi guestFn_process_unchecked_system_transaction)sys/\
Ya out(strlit "si")si/\w2n YG<=w2n ptr/\w2n ptr+40<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hp/\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached QG.entry_call start q probe ->memory probe ptr=memory out ptr ->YQ0 probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yj5G input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)as(s&si&pl&bs&hdr& (floor&Ptr&Low&High) &Table&Site&Next&Si&Front&PtrSi&Gap&PlHi&BsHi&Bs&Test).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuq start s lower M(Yae _ _ _ D)Prior Saved Site ltac:(pose proof(YaE _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycuo _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y2J)Yow s Yzb t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
rewrite(Ymc _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yar _ _(proj1 block_pointer_after_init) (before_mark(YkG "execute_block")Yow,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycr5 s last hp fp sp Ms P O Run);lia).
exists t,si,pl,bs,hdr;split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(YpQ _(YsP _)_(YbJE _) (before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqk s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[rewrite Gbs;exact Bs|]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End QcpC.
Module QcpD.
 
Import QaV Qac Qbc Qc5 Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaZ6 QaZ3 QcX QdS QaC QaY QaYk QeR QbT QaX5 Qg4 QaN QY.
Import extra.
Import Qavb Qcp6 Qcp7 Qcp8 Qcp9 QcpA QcpB QcpC QfA Qaz QaiA Qava.
Theorem Yj5I input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+136<=w2n pl/\reached QG.entry_call start Yas s/\reached Yas s(Yi guestFn_process_unchecked_system_transaction)sys/\
YaJ(w2n hdr)(globals s) /\YcA s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Ysf s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(YcyZ input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
destruct(Yj5H input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)as(s' &si' &unused_pl&unused_bs&unused_hp&_&_&Visit' &_&Slot&Front' &Bound&_).
assert(s'=s)by(exact(YeH9 start s' s(evaluate_decls_functions _ guestAst s0 D)Visit' Visit));subst s'.
unfold Ya in Slot;rewrite Si in Slot;injection Slot as<-.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YP _ _ Cs _ _ Visit)as C.
change(reached(Seq Yoc Yauo)s(Yi guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start YiU entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(Ysf(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaJ(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+change(YcA(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaU _ _(proj1 header_excludes_system)Yauo _ _ sys(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QcpD.
Module QcpE.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY0 QaY1 QbT Qht QMC Qcw Qai QyB Qkp Qpw QjL QaZ7 QaZ8 QeR QQJ Qdr Qa5n QCG QZ Qad QaXH QaH.
Import alignment.
Import QhR.
Import QfA Qaz Qavb Qavc Qcp6 Qcp7 Qcp8 Qcp9 QcpA QcpB QcpC QcpD.
Theorem Yj5J input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+136<=w2n pl/\reached QG.entry_call start Ysj t/\reached Ysj t(Yi guestFn_process_unchecked_system_transaction)sys/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaK t hp fp sp/\Ybz hp fp sp/\YcA t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yan t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr/\Ysf t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(Yj5I input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&pl&rows&n&bs&Earlier&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtE(Seq Yp7 Ysj))s(Yi guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtE _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yp7 _ _ sys(Yfi _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtE,_)=(None,_),B:evaluate(Yp7,_)=(None,_) |- _=>destruct(Ycv5 _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(Ycyk _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ycyj _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yab bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtE,s)=(None,?allocated),Clear:evaluate(Yp7,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(YcvF allocated t bo(proj1(YQ _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7A;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:Ysf t bs).
{ apply(YcnB s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QcpE.
Module QcpF.
 
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx QfA Qaz Qavc Qavd Qcp6 Qcp7 Qcp8 Qcp9 QcpA QcpB QcpC QcpD QcpE.
Theorem Yj5K input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+136<=w2n pl/\reached QG.entry_call start YaV b/\reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\YKJ b hdr bo/\w2n bo+88<=w2n arr/\Yof b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Ysf b bs/\YTN b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(Yj5J input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&Earlier&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKJ s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Yof s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YcxV s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(YcxX u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YcxY v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(Ycyi _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Ycyb s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:Ysf b bs).
{ apply(YcnB s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(Ycxa s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(YcvE _ _ hdr bo Mb A Kept H)as Layout;pose proof(Ycxb _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(Ycym _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YTN ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Ycyb b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:Ysf post bs)by(apply(YcnB b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End QcpF.
Module QcpG.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qaz.
Import Qavb Qavc Qavd QaiA Qava QfA QqW QpV Qp3 Qlg Qcp5 QcpF.
 
Theorem Yj5L input ctxt s0 k b sys lower pl key p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(exists target,Ya sys(strlit "target")target) ->List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord p) ->w2n p+16<=w2n pl.
Proof.
intros D start Site Pl Sys Cut U P(target&Target)Member Bind.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
destruct(YcRU start sys target C Sys Target)as(k2&Member2&Bind2).
destruct(Yj5K input ctxt s0 k sys lower target D Sys Cut U P Target)as(b1&hdr&bo1&arr1&pl1&rows1&n1&bs1&Bound&Path&_&_&_&_& (Loc&_) &_).
assert(b1=b)by exact(YfH start b1 b C Path Site);subst b1.
unfold Ya in Pl,Loc;rewrite Pl in Loc;injection Loc as<-.
pose proof(Yj5A input ctxt s0 k sys key k2 p target D Sys Member Bind Member2 Bind2);lia.
Qed.
End QcpG.
Module QcpH.
 
Import Qavd Qlg QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QZ Qf0 Qcq QaI Qgl Qjw QbN Qck Qvu QbG Qce6 Qce7 QqW Qahn Qb0X QceC.
Import QdR.
Import Qp3 Qxj QceF QUW Qdw Qb2 QT Qdp Qan Qex QND QQ QpE Qai Qaf QJ Qac Qqt QeT QCJ Qcdz Qaa QN QG QTK QcHL QcHP QSM Qam.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qdg Qdm QeG QH6 QH1 QG4 QA9 QHv QG2 QG5 Qo9 QmT QiV QdJ Qao Qc2y QceG QcpG.
Theorem Yj5M input ctxt s0 k b u args sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->history_cache_origin b u args ->YyB args u sys ->reached QG.entry_call start body sys ->lower<=clock sys ->Yim3 start b lower ->
(exists target,Ya sys(strlit "target")target) ->forall key cell,List.In key Yt8 ->FLOOKUP(globals sys)key=Some(ValWord cell) ->memory sys cell=memory b cell.
Proof.
intros D start Site U P(_&_&z&Run&Time&Frame0)Entry Hist Cut Writers Target key cell Member Bind0.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ _ D)]).
assert(Payload:forall pl,Ya b(strlit "pl")pl ->w2n cell+16<=w2n pl)by(intros pl L;exact(Yj5L input ctxt s0 k b sys lower pl key cell D Site L Hist Cut U P Target Member Bind0)).
destruct Entry as(vs&fn&hs&rt&_&_& ->).
change(lower<=clock u-1)in Cut.
destruct beacon_call_shape as(Sb&Ab).
assert(At:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(YZY b z YkW(YP _ _(proj1 M0)_ _(Yn _ _ _ _ _ _ Site At))Run)as(ls&val&fin&Done& -> &Reach&Ent).
set(sys:=set_locals ls(dec_clock b))in*.
pose proof(Yn _ _ _ _ _ _ At Reach)as Direct.
pose proof(Yn _ _ _ _ _ _ Site Direct)as Sys.
assert(T:lower<=clock fin)by(change(clock u<=clock fin)in Time;lia).
destruct(Yim2 input ctxt s0 k b sys lower D Site Direct eq_refl
ltac:(pose proof(evaluate_clock _ _ _ _ Done);lia)U P)as(bo&Name&Prepared).
pose proof((proj1(forallb_forall _ _))previous_system_target_checks key Member)as Ch.
unfold Yils in Ch;repeat rewrite Bool.andb_true_iff in Ch;destruct Ch as((Check&_) &_).
pose proof(Yar key _(proj1(Ycvd key Member)) (_,sys) (YP _ _(proj1 M0)_ _ Sys)Check _ _ Done)as Keep.
cbn[snd]in Keep.
assert(Bind:FLOOKUP(globals sys)key=Some(ValWord cell)).
{ rewrite<-Keep;change(FLOOKUP(globals(Yl(set_locals(locals b)fin)))key=Some(ValWord cell)).
rewrite<-Frame0;exact Bind0. }
change(memory(Yl u)cell=memory sys cell);rewrite Frame0;change(memory fin cell=memory sys cell).
pose proof(Writers ls val fin Ent Sys Done T bo key cell Name Prepared Member Bind Payload)as Sites.
pose proof Prepared as Prepared0;destruct Prepared as(bs&pl&rows&n&arr&Base&Bs&Init&Front&Lo&K).
destruct(Yilr input ctxt s0 k sys cell key D Sys Member Bind)as(b0&B0&High);rewrite Bs in B0;injection B0 as<-.
destruct(Ydaf start sys key M0(Yae _ _ _ D)Sys Member)as(x&post&nib&_&_&_&Above&_&_&Lookup&_);rewrite Bind in Lookup;injection Lookup as<-.
assert(Small:88<=w2n cell)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yilx input ctxt s0 k sys fin(lower)bs pl rows n bo arr val key cell D Sys U P T Done Base Bs Init Front Lo Member Bind Small ltac:(lia))as(w&last&msg&tx&log&builder&target&_&Prefix&_&Way&Tail&Frame&Clock&Msg&Order&Gr&fence&first&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(Yn _ _ _ _ _ _ Sys Way)as Root.
pose proof(proj2(Yal _ _(proj1 Qgo.block_output_name_checked)_ _ _ _(YP _ _(proj1 M)_ _ Sys)
(eq_refl:keeps_key(strlit "bo")Qgo.Yny(Yi guestFn_process_unchecked_system_transaction)=true)Way))as Stable.
rewrite(f_equal(fun x=>memory x cell)Frame:memory fin cell=memory last cell),<-Prefix.
destruct Sites as(Pm&Inc).
pose proof(proj1(YhTJ start sys lower cell(YP _ _(proj1 M)_ _ Sys)Pm Inc w Way))as Wrap.
apply(Yilq start w last lower bo cell val M B U P ltac:(lia)Root(eq_trans Stable Name)Tail ltac:(lia)).
- intros en z out Arg Link Local Entry Exec Credit Be.
pose proof(Ycm w en bs pl rows n bo arr tx log builder msg fence first Link(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Group))as Tables.
pose proof(path_mapped _ _ _ _ M Entry)as Me.
destruct(YIt start w msg lower M B Root U P
ltac:(pose proof(YaE _ _ _ _ Local);pose proof(evaluate_clock _ _ _ _ Exec);lia)Msg)as(ptr&Good&Region&Field).
assert(Reg:YpF en msg)by(eapply Y0i;[exact(f_equal(@globals 64 _)Link)|exact Region]).
assert(Fld:Yj en msg 24=panSem.Word ptr)by(change(Yj(Yl en)msg 24=panSem.Word ptr);rewrite Link;exact Field).
pose proof Tables as(h&old&fresh&warm&Hp&_&Hi&Tx&Fence&Msg0&First&Top&_).
destruct(YAW en z _(proj1 Me)Exec)as(o&V&H&Fit).
unfold ValWord in V;injection V as<-;unfold Yo in Hp;rewrite Hp in H;injection H as ->.
change(w2n out<=scratchStart)in Hi;specialize(Fit Hi).
assert(Below:w2n cell+8<=w2n out)by lia.
exact(YePw en z out cell msg ptr Me(Arg msg Msg)Reg Fld Good Exec Below
ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Fit;lia)
(Wrap en z out Link(Yn _ _ _ _ _ _ Way Local)Entry Exec Credit out Below(N.le_refl _))).
- intros en z out uInc v Here _ _ _ _ _ _ _ _ RunInc _.
exact(Inc uInc v(Yn _ _ _ _ _ _ Way Here)RunInc).
Qed.
End QcpH.
Module QcpI.
 
Import Qavd Qlg QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QZ Qf0 Qcq QaI Qgl Qjw QbN Qck Qvu QbG Qce6 Qce7 QqW Qahn Qb0X QceC.
Import QdR.
Import Qp3 Qxj QceF QUW Qdw Qb2 QT Qdp Qan Qex QND QQ QpE Qai Qaf QJ Qac Qqt QeT QCJ Qcdz Qaa QN QG QTK QcHL QcHP QSM Qam.
Open Scope N_scope.
Local Opaque guestAst Yh evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qdg Qdm QeG QH6 QH1 QG4 QA9 QHv QG2 QG5 Qo9 QmT QiV QdJ Qao Qc2y QceG QcpH Qtt QuA Qcp4 QcpG QcH4 QaiD Qce7 Qlg QceQ Qrh Qp3 QqW Qjg QdD.
Local Opaque evaluate Yh guestAst.
Example beacon_site_keeps_addresses:forallb(fun key=>keeps_key key YEi YaV)Yt8=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj5N {F}(b sys:state 64 F)key:code b=Yh ->reached YaV b body sys ->List.In key Yt8 ->FLOOKUP(globals sys)key=FLOOKUP(globals b)key.
Proof.
intros C Path In;exact(proj2(Yal _ _(proj1(Ycvd key In))_ _ _ _ C((proj1(forallb_forall _ _))beacon_site_keeps_addresses key In)Path)).
Qed.
Theorem Yj5O input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached QG.entry_call start body sys ->
(exists target,Ya sys(strlit "target")target) ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached YaV b body sys.
Proof.
intros D start Rb Root(target&Target)Cut U P.
destruct(YdbC input ctxt s0 k sys lower target D Root Target Cut U P)as(b1&B1&Path&_).
pose proof(YfH start b b1(evaluate_decls_functions _ guestAst s0 D)Rb B1)as<-;exact Path.
Qed.
 
Theorem Yj5P input ctxt s0 k b sys lower pl bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yj47 start sys pl bs ->YEK sys.
Proof.
intros D start Rb Pl Root Bs Cut U P Kept.
refine(Yhrq input ctxt s0 k sys lower D Root U P Cut _).
intros b1 first target Rb1 First Frame _ Target.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
pose proof(YfH start b b1 C Rb Rb1)as<-.
change(memory sys target=memory(Yl first)target);rewrite Frame;change(memory sys target=memory b target).
pose proof(Yj5O input ctxt s0 k b sys lower D Rb Root(ex_intro _ target Target)Cut U P)as Path.
destruct(YcRU start sys target C Root Target)as(key&In&Bind).
destruct(Yilr input ctxt s0 k sys target key D Root In Bind)as(bs1&Bs1&Room).
rewrite Bs in Bs1;injection Bs1 as<-.
refine(Kept b key target Rb In _(Yj54 input ctxt s0 k sys target D Root Target)
(Yj5L input ctxt s0 k b sys lower pl key target D Rb Pl Root Cut U P(ex_intro _ target Target)In Bind)Room).
rewrite<-(Yj5N b sys key(YP _ _ C _ _ Rb)Path In);exact Bind.
Qed.
 
Theorem Yj5Q input ctxt s0 k b h args sys lower pl bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->history_cache_origin b h args ->YyB args h sys ->reached QG.entry_call start body sys ->lower<=clock sys ->(exists target,Ya sys(strlit "target")target) ->Yj47 start sys pl bs.
Proof.
intros D start U P Rb Origin Entry Root Cut Target b1 key p Rb1 In Bind _ _ _.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
pose proof(YfH start b b1 C Rb Rb1)as<-.
pose proof(Yj5O input ctxt s0 k b sys lower D Rb Root Target Cut U P)as Path.
refine(Yj5M input ctxt s0 k b h args sys lower D Rb U P Origin Entry Root Cut(YimG input ctxt s0 k b lower D Rb U P)Target key p In _).
rewrite(Yj5N b sys key(YP _ _ C _ _ Rb)Path In);exact Bind.
Qed.
End QcpI.
Module QcpJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Import words.
Import Q7d Qahn QqW Qsh Qlg Qany Qane Qu7 QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qca Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbB QU QaX.
Import Qbw QjR Qaz Qdm QiH Qc2 Qb1 Qb7 QaV QBY Qvb Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x Qb0Z QcSo QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Import Base.
Import Qav Q7s QcSw Qi0 Qjp Qcf QB1 Qar QjF QY Qky Qan Qbg QD9 QaN Qw3 Qa6 QSV Qe2 Qmi Qaf Qb8 Qe9 Qas Qaz Qbf Qad QU QaG Qak QaL QaE Qat Qg2 Qyp QbY Qbl QaV QZ6 Qbo QgP Qdj QvW Qjz QgE QVF QcSx QcSy QcSz QcT5 QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Import HostMemory.
Import pan_commonProps.
Import QlS QhH Qp6 QcT9 Qc0 Qbm Qfc QcT6 QcTA Qcl QYY QcTF QTL QZG QNN Q4v Qdh QbP Qj7 QkB Qev QmQ QMt QN6 Qff Qlg Qdp Qb0Y Qc9 QMu Qpp QOT QOl Qd8 QbA QN5 QrD Qjs.
Import QcZw Qcal Qqb Qkq Qvf Qr6 QuS QrS Qb9 Qcam Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QBH QuM Q5E QeE Qqw Qnp QaA Qb6 Qfo Q8N QbT Qar Qdz Qca Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qe9 QhQ QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid QWA QcTb Qu6 QfO Qcbe Qcbb Qcbc Qcbd QdW Qlz QmA QdB Qcbg Qcc4 Qm4.
Import QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Q80 Qmm Qls Qca7 QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI QcYv QYw QnM QYl QcTZ QHB QT9 Qcd8 Qu5 QBx QcP7 QJL Qwe QlT QjT Qja.
Import Qmh.
Import QMs Qk1 QOq QtU Qw3 Qg2 QgE QPW Qui QJm Qbe Q1t Qil QbNv Qmv QLN Qut Qxv QgP.
Import QQ1 Q9P QbM4 Q6f Qi0 QZp QkT QoB.
Import QPQ QCZ Q7r Q9O Qm5 QaD Qa6 Q43 QdC Qaz Qbv Q1Y Qn5 Q95 QzQ QAZ Qcy QQd Q4w.
Import QXI Qq1 QdT QbDU QbAX QbAU QjM Qfb QbAW Qb4 Qq5.
Import QjA SiteTracker.
Import Q1j QYG Qw2 QlO QcA QdN QW1 Qj4 Q8X QbQ0 QMi.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci QaP QaU Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QjG QjW QNz Q6g Qiz QqU.
Import QDl Q14 Q2g QVu.
Import QbS QbDl QT8.
Import QGX Qrg Qw4 Qxb Qd2 QnZ QBs QHE QNk QBe Qt2 Qgx QLg.
Import QHF QOX Q4h Qkf QKF QVP QAO Q83 QBh Qjc QTP Qf9 QBl QbDc Qjo QpS Qi1 QCU Q3p QbDd QbDe QbDf QQ5 QbDg QbDj.
Import Q0t.
Import QbPU Qxu QGd QrM QbPj Q7n QbQ1.
Import QwX Qvp Qrk Qyu QmZ Qer Q2D QbPZ QbPa QbPb Qv5 QkD QbPY Qia Qjd Qjj Qjv QrW Qet Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs QQv Qmy QmL Qw7 QqG QNJ QNZ Q8I QoG Qd5 Qey.
Import Qo5 Qc8 Qrv Qeh Q2E Qcg Qn4 Qvz QvN Qh4 QAF QMZ QuG Qzh Qno Qqn QJg QkK QqD QIY QFV QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QsR Qqd Qoe.
Import QpU.
Import Qhi.
Import Qpz Qcc QCO Qjr QbX Qrx Qcv QNY QO7 QdZ Qk9 Qfq QaF Qdv QJE QVH QBF Q9t QUJ QoR Qhr QcW Qv3 QdY QeF Qei Qbn QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi QpL Qgk QhO Qxd QBX Qmt QiO Qom QqV Ql8 Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QcH Qe8 QkU Qth QuB QC3 QDj QgQ Qgp QiW QbD QnT QbG QCz Qqi QtM QEK QDQ QCL QbY Qo1 Qkl Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qas Qa3 Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw Qdb Qbx.
Import QFm QdM QqB Qab QmX Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN Qto QwF QbM Qa1 QfN Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 Q5Y Qct.
Import QaF4 QjO Qow Qc7 QlN Qbt QV2 Qdu Q8a.
Import QeM QnP Qdk QbH.
Import Qf4 QlR QhW Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import QnL QoC Qp9 Qo2 QaN Ql4 QoK Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QiR Qsm QbQ9 Qso QbQA QiC Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN QTy Qoo QZ5.
Import QKF QagN QaqQ Qut QaqS QadR QadQ Qa9P.
Import Qx9 QW2 QV5 QIT QGE QBq QpL QPz QJw Qwx QxA.
Import QIe QNw Qcs Qi3 Qj1 QfR QcU QkW QWy QbRJ QBx QbRK Qch QAP Qyu Qh4 Qiq Qns QlL Qdm Qbz QaX QaM QDm QET QaKA QDn QX0 QfZ QtU Qiz Qmh QjG QxY QkF.
Import QYC Qk5 QQJ QFf Qgp.
Import Q1I Qno.
Import Q3f Q0L QQp Q2Z QOV Q3I Q2f QbH QYT QYE.
Import QBW QwF Qsk Qx3 QG3 Qvz Qfe Qto QCo QCp QFH QGK Qju Qyi QiD Qde.
Import QGW QIN QzM QxC QqB QdM.
Import Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd Q2V QJ2 QLs Q3o QTt QnO Q36 QaS QmI QZb Q3O QyQ Q0k Q4l QYV QLN QT5 QDA QLO Qf7 Q2l.
Import QdE QQR QSA QmH QVr QVA QSJ QVI QSC QAF QBe Qt2 Qi1 QpS QBs QoS Qgq Qqy QzV QuG Q8s.
Import Qwe QlT QjT Qja QcM Qrk QXM QYX QAw Qh5 Qkf Qqn QH8 Qrz Qyx QqY Qaya QaMh QTD QWx QTn QakK QRG QNS QvL QRa QQz QDb QDC QSO Q9L QSN Qkt QsL Qwt.
Import QXc Qzh QbDZ QbbU Qwc QbNo Qbrd Qbfx QbiG QU4 QUG QQ4 QB4 Qbre QyS QBr Q8W Qbrt.
Import Q49 Q6j QEM QbA3 QbA0 QzS QAT Q87 QRV Q2k QPR Qzg Qs5 QiJ Q9m Q3X Qy7 QbQl QLT Qbf QeZ QKv QkL QiM Qdb Qte QuH QcW QjB Qbx Qkq QON QAa Qqu Qi4 Qiu Qmf QC1 QzI QZY Qwd Qkd Qqv QW6 Q46 Qr1 QwN Qwk QKY QVo QBo Qgd Qj2 Qe7 QtV QbO Quh QUU Qwo.
Import Q1Z BBCopy.
Import QRZ Qyw Qyh QVG QP7 QpY Qkx.
Import Qpi Qnm Qcx QgB Q4S QrR QpP Qsi QeI Qgl QaI Ql9 QkC Qas QVx Qgv Qjh Qfa Qh8 Qjt Qb0 QjX QdV QZm QGf QGC QUf QLP Q1P QfL QnE.
Import Qnk BBPc Q47 Q48 QpM Qm9 Qxu QP3 QZL QzT Qcr Qt3 QpF Qh9 QeX Qoz Qi8 QRe QMD QUB Q5w.
Import Qbrq Qv7 Qkv Q8Q QVb QwH QbQP Qa9c Qbri Qyk Q2w QAo Qbrj Qd5 QbV Qjo Qvo QGD QGh.
Import QbN Qbr Qai QbE Qmn QVy QgO QjL Qc8 QL5 QgM QV3 Qck Qjw Qgg Qc6 Qdn Qjm QWd Qda QAl Qvg QmJ QcH QyE Qaj Qav QXk Qo9 QiV Qe9 QvC Qeg Qmi QNF QJ6 QyM Qn3 QXd Q5z QdG Qdj QrE QSW QbQ QPP QrL QTo QTu QFj Qga QC0 Q2d Qfv Qaad Qkr QbB Qbj QMr Qof QiH QgG QPk QZ8 Qt4 QCe Qbm Qpm QdI Qabx QcQ QeW QWJ QcC QqE Qly QhO QgH Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qcp QhF Qacy QeQ Qbh QkA QDx Qd2 QGi QBK QaL Qpj Q7U QN4 QUS QdR QRo QaG.
Import Qcd9 Qb8a QcdA QOx Qb8Z QbQO Ql8 Q7R Q6C QHM Q19 Qan Qbg2 Qbrv Qbrk Qbrl Qui.
Import QpU QJv QcJ.
Import Qbrf Qbrg Qbfy Q8Z QbiE QU6 Q96 QbP QfQ QbK QnW QJE QbQz QNY Qb9u QVl QcZe QcZf QeN Qa8 Qf9 Qd3 QcZd QcZi QmG Qv3 Qrq QxF QQ3 QoT Qce Qxb QUT QbbT Qbru Qbrh QcZj Qbfz QcQj QbS QbQE Q7h Q5v Qb6 QHf Qqz Qb5 QcZ QcZg QcQ9 Qkk Q7j QcQX QcQa Q8O QcQA Q23 Qaz Qcu Qfq QRr Qku QaQ Q4z QjO QQX Q8z QZI QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj QOP Q74 QdN QhC QpQ QxL QRO QQk QHa QDg QoF QaD QkZ Qar QaH QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qi7 Qjx.
Import Qc0 ProtectedGlobal.
Import Qdv Qf5 Qkz QkM QdH Qe0 Qa6 Qe5 Qlv Qka QdZ.
Import Quq Qgk QjV QkX QkP Qa2 Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv Q91 Q76 Q86 QMF QhC QQ9.
Import QbQY QQz QPa.
Import QSO QDC QBr Qd3 Qql QRa QFp Qmd Qi3 QfE Qcn QaS QIj.
Import QkP Qc0 Qdv Qlv Qf5 QjV QeF Qki Qka QkX QdZ QiX.
Import Quq Qqe Qum RunInvCont.
Import Qot Qux Qh7 Qtw.
Import QE6 QBS QbN QFC Qdx QcG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 QaM Qvu Qbj Quf Qdn Qiw QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qrh QfZ Qdq QfC QEu QDW QbC QgP QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qtq Qzk QDq Qii QEo QER QHe Qdr Qgd Qs0 Qpb Qpx QkY QbY Qmy Qd5 QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qv9.
Import QA2 QA5 QEW QGv QGQ LowCells QGU QGV QGw QGB QiZ.
Import QFU QG4 QFL QiV QA9 QHv Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qb1 Qaz QgK Qfc Qkh QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog QiS QCP Qwt QDa Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qda Qfy Qf2 Qa4 QcU QbQ QdQ QeK Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx Qg9 QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qgc Qgn Qj5 QgN QlU QdD Qu7 QH5 Qob QHA Qwr Qh2 QH3 QIF QIQ QIC QJI QKg QI5 QJT QJV QKh QJW QKr Qm2 QKz QJU QKf QKn Qmv QJG QJF QKe QiW Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QdP Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll Qy4 QjL Qxe Qx6 QfR QyB QxU Qy6 QzU QAE QIJ QIO QIV QkU QIP QJn QKo QiT QJY QKx Qb4 QgE Qfe Qc5 QcH QlW Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QJo QIR Qqj QKt QfK Qyv Qua QKW QJZ QJf QIt QIb QHC QGP QHY QtQ QoM QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK QjC QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qnt Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QA3 QDH QDY QDZ QD8 QDy QDz QK4.
Import Qyl QxM Qxj QuX QGj QLd QKQ Qqp Qow QqO QKA QEZ QGJ QKu QLl QxV QIv QoJ QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QAf QLh QLp QJ0 QLw QE5 QLA QLq Qkw Qdi Qph Qs1 Qnl QdO QlC Qeo Qef QqF.
Import QA1 Qi6 QdI Qj0.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qcx QcY ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR.
Import Qc8 Qch Qsa Qav.
Import Q77 Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq QaV QbQr QbQt Q2W Qu1 Qns Qab QaJ Qdm Qbz Qaj QpK Qqa Qag Qcc QkA QP1 Qyu QaJu QlL QU Qvt.
Import QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU QxW Qam Qx5 Qgw Qah QET QN8 QbD.
Import Qpz Qbt QbX Qrx QDm Qkf QSk QCO QadL QaU Qja QbG Qay Qde Qac QaC QbJ Qe5 QdY QnJ Qje Qeh Qpy Qy7 QbZ Qat QaE QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq QT QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qbf QaO Qak QaG QqD QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ QJK QtU Qc7 QJA Qby QjT QZ5 QcM Qcg QiD QzV Qwe Q3g QbKp QjO QRo Q6j QcdB QcdC Qbl Qh5 QZ QbO QpS Qjo Qf9 Qi1 QbrK Qnc QfP QcZ QxY QbrL Qqz Qap Qad Qb0 Qqy Qce.
Import Qfr Qdb QY Qgq QcW FrameIterationWork Qba QbV QaF Qbx Qa1 QaK QJ Qa8.
Import QbrM Qsd Q49 QHt Qv7 Q33 Qey Qul Qzu Q0u Qai Qej Qer QdF Qaa QN QZK Qwm QBb QjE QG Qh9 QlA.
Import QrM Qag QbY Qc7 Qci QdM Qd5 Qcc QjA QlN QjW QmZ QqP Qiz QoB Qrd QbG QaU QbS QnA Qdj Qk1 Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qta Que QjE QvH Qu9 QpF Qh9 Quj Qvn Qve QtY QvK QvM QvO Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP.
Import Qs8.
Import QU Qar QG QN QaK QJ.
Import FrameIterationWork.
Import Qbk Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QBb Q0J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QkQ QkF QmO Qb2 Qul Qvp QY QcdD Qjd Qca Qdp Qte QuH Qex Qb5i Qzu QPI Qet QjB Qch QaN Qjv QpE QfW Qjj QoO Qqt QxT Qv5 Qia Qwm QjE QwX Qqu QvN Qae QmX Qt3 Qh9 Q66 QcHP QCj QqZ QSM Qam Qbf Qcdk QQN QCR QOe QlA Qa4 QHr QiB.
Import QcJa QcJT Qcdu Qcdm Q7C Q81 Qyb QUW QXW Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp.
Import QcYa Qav QbK QpG QON Qfo.
Import QaA Qey QfL QiE Qar Qb5 Qhr QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qah QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qaz Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW Qcb QKC Qoq QJd QsJ QvZ Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY QcZJ QbV Qie QcVK QtC QZe QeN QjT Qcv Qiq QJ QoR Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qr6 Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus.
Import panSem.
Import QBT Qanx QBL QhL Qb7 Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Qlg QgT Q9w Qgo QmU QT9 QcoJ Qcd8 QYy QaK Qb2 Q5F QRI QLK.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB QbXK QcBt Qc2z Qdw QTZ Qb2 QbWe QbW QT Qag QU QcdD Qca Qdp Qav QJi QJp QpT Qur Qan QIL Qaj QaM QwI Qex Qa7 Qb7 QcHI QQ QWS QMy QpE Qab Qai Qaf QJ QoO Qac Qqt QXD Qaa QN QG Qaz Qbv QcHL QcHP QSM Qam Qlg Q81 QTK Q62 QND Qc2y Q4F QGe QcHD QlA Qcdv QY QiB QHr Qa4 Qzw Qcdz Qcdy QeT QXW Qcb QaiD Q7C QcC6 QUW QCJ Q6S.
Import panSem.
Import QwI QBE Qu2.
Import panSem.
Import Qtt QcoY Qtz Q5E Qcgk.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QcpI.
 
Theorem Yj5R input ctxt s0 k b h args sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->QUW.history_cache_origin b h args ->YyB args h sys ->reached QG.entry_call start body sys ->lower<=clock sys ->(exists target,Ya sys(strlit "target")target) ->exists bo arr pl rows n bs cell,Ya b(strlit "pl")pl/\FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\
w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo/\w2n YG<=w2n bs/\
YbR b bo arr pl rows n bs cell/\count_state start sys bo arr pl rows n bs cell.
Proof.
intros D start U P Rb Origin Entry Root1 Time Named.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
pose proof Origin as(Hist&_&z0&RunB&Thz&FrameH).
assert(FrameS:Yl sys=Yl h)by(destruct Entry as(vs&fn&ls&rt&_&_& ->);reflexivity).
assert(Th:lower<=clock h)by(destruct Entry as(vs&fn&ls&rt&_&_& ->);change(lower<=clock h-1)in Time;lia).
rename h into hc;rename args into hargs0;rename sys into cur;rename Entry into EntryCur;rename Time into TimeCur.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(YZY b z0 YkW(proj1(path_mapped _ _ _ _ M Rb))RunB)as(ls0&rv0&fin0&Done0&Z0&Reach0&EntryB).
assert(Tfin:lower<=clock fin0)by(subst z0;change(clock hc<=clock fin0)in Thz;lia).
set(sys:=set_locals ls0(dec_clock b))in*.
assert(Tfirst:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Done0);lia).
assert(First:reached YaV b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(Yhp5 input ctxt s0 k b sys lower D Rb First Tfirst U P)as(bo&arr&pl&rows&n&bs&ws&Wsn&Pl&Sw&Low&Cat).
assert(Rsys:reached YaV b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Done0);lia).
assert(Gsys:globals sys=globals b)by reflexivity.
assert(Tb:lower<=clock b)by(pose proof(YaE _ _ _ _ Rsys);lia).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(YXx start b lower M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(hx&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconPair:forall ls rv z,let sys0:=set_locals ls(dec_clock b)in
YyB YkW b sys0 ->reached QG.entry_call start body sys0 ->evaluate(body,sys0)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhsV start lower bo arr pl rows n bs ws(be+n2w 32)%w sys0 z rv/\
YP1 start sys0 lower(bo+n2w 32)%w/\(Yhi6 start sys0 bs arr/\YcG z bs)).
{ intros ls rv z sys0 Entry0 Root0 Run Cut.
pose proof(YhTL input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB)as RoomB.
pose proof(YgQv YkW sys0 input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0)as Band.
destruct(Yhi8 input ctxt s0 k b sys0 z lower bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry0 Root0 U P Cut Run Cat Sw Low Band RoomB(fun j=>Yhhq YkW sys0 j input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB Entry0 Root0))as(Early& (MarkCache&Join&Index) & (P24&P32) &Env).
exact(conj(conj Early(conj Join(conj P24 Env)))(conj P32(conj MarkCache Index))). }
assert(Beacon:YhsW start lower bo arr pl rows n bs ws(be+n2w 32)%w b b YkW).
{ intros ls rv z sys0 Entry0 Root0 _ _ _ Run Cut;exact(proj1(BeaconPair ls rv z Entry0 Root0 Run Cut)). }
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _ lower bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0 Beacon before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(Call0:YyB YkW b sys)by exact EntryB.
destruct(BeaconPair ls0 rv0 fin0 Call0 Root Done0 Tfin)as((_&Join&_) &_&Mark&Index).
pose proof(Yilc start sys bs arr(YP _ _(proj1 M)_ _ Root)Mark)as Incorporate.
pose proof(YiOH input ctxt s0 k b sys lower bs arr D U P Rb First Tfirst(proj1(proj1 Cat)))as FirstCache.
pose proof(YiQ5 start sys fin0 rv0 lower bs pl rows n bo arr ws M B U P Root Done0 Tfin Sponge Join(Incorporate FirstCache))as Cache0.
assert(FrameF:Yl cur=Yl fin0)by(rewrite FrameS,FrameH,Z0;reflexivity).
assert(Gz:Yga b bo arr pl rows n bs ws z0)by exact(proj1(BeaconJ z0 ltac:(rewrite(proj2 beacon_call_shape);exact RunB)ltac:(rewrite Z0;exact Tfin)
(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl)))).
pose proof(Yexh b bo arr pl rows n bs ws z0 cur ltac:(rewrite FrameS;exact FrameH)Gz)as Gc.
pose proof(proj2(proj1(proj2 Gc))ws eq_refl)as CatC.
assert(EntryC:YdW start b bs arr).
{ change(YdW start(Yl b)bs arr);exact FirstCache. }
pose proof(Yild start b lower bo arr pl rows n bs ws M B U P Rb Sponge EntryC(fun ls rv z E R S T=>conj(proj1(proj2(proj2(BeaconPair ls rv z E R S T))))(proj1(proj2(proj1(BeaconPair ls rv z E R S T)))))hc hargs0 Origin Th)as Reservations.
pose proof Reservations as(_&dirH&ReadsH&_&OrdH).
exists bo,arr,pl,rows,n,bs,ws.
split;[exact Pl|split;[exact Wsn|split;[exact(proj1(proj1 Cat))|split;[exact Sw|split;[exact Low|split;[exact BeforeKey|split;[lia|split;[exact Sponge|split;[exact Cat|]]]]]]]]].
split;[|exact(Yefq cur bo arr(n2w 0) (proj1(proj1(proj2 Gc))))].
split;[|split].
3:{ exact(Yj5Q input ctxt s0 k b hc hargs0 cur lower pl bs D U P Rb Origin EntryCur Root1 TimeCur Named). }
2:{ intros hC HpC _.
pose proof(Yij2 hc cur bs arr FrameS Reservations)as(Hand&dirC&_&HeadC&_).
pose proof CatC as(_&_&_&h9&dir9&ps9&rs9&zs9&kb9&fl9&Dir9&_&_&_&Kb9&KeyEnd9&_).
refine(Yj2s cur bs arr kb9 Hand(HeadC _)Kb9(ex_intro _ hC HpC)ltac:(lia)).
intros buf tab KbC TbC.
exact(proj2(proj2(Yipc input ctxt s0 k b hc cur hargs0 lower body cur dir9 buf D Rb Hist EntryCur Root1 TimeCur U P(reached_root _ _)(proj1(proj2 Dir9))KbC)tab TbC)). }
split;[exact CatC|split;[change(YdW start(Yl cur)bs arr);rewrite FrameF;exact Cache0|]].
split;[exact(Ynp fin0 cur bs FrameF Index)|split].
{ destruct(Yhcn hc cur dirH FrameS ReadsH)as(R1&Z1);exact(YhdK cur dirH R1 Z1). }
intros buf Name w q(hp0&H0&_&_&_&Cw)c k0 Sg.
change(FLOOKUP(globals cur)YbC=Some(ValWord buf))in Name.
assert(NameH:FLOOKUP(globals hc)YbC=Some(ValWord buf))by(rewrite<-(f_equal(@globals _ _)FrameS:globals cur=globals hc);exact Name).
assert(HeapH:Yo hc hp0)by(unfold Yo;rewrite<-(f_equal(@globals _ _)FrameS:globals cur=globals hc);exact H0).
assert(CacheH:YbX hc hp0 w q)by(change(YbX(Yl hc)hp0 w q);rewrite<-FrameS;exact Cw).
exact(OrdH buf NameH hp0 w q HeapH CacheH c k0 Sg).
Qed.
End QcpJ.
Module Qj6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Import words.
Import Q7d Qahn QqW Qsh Qlg Qany Qane Qu7 QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qca Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbB QU QaX.
Import Qbw QjR Qaz Qdm QiH Qc2 Qb1 Qb7 QaV QBY Qvb Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x Qb0Z QcSo QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Import Base.
Import Qav Q7s QcSw Qi0 Qjp Qcf QB1 Qar QjF QY Qky Qan Qbg QD9 QaN Qw3 Qa6 QSV Qe2 Qmi Qaf Qb8 Qe9 Qas Qaz Qbf Qad QU QaG Qak QaL QaE Qat Qg2 Qyp QbY Qbl QaV QZ6 Qbo QgP Qdj QvW Qjz QgE QVF QcSx QcSy QcSz QcT5 QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Import HostMemory.
Import pan_commonProps.
Import QlS QhH Qp6 QcT9 Qc0 Qbm Qfc QcT6 QcTA Qcl QYY QcTF QTL QZG QNN Q4v Qdh QbP Qj7 QkB Qev QmQ QMt QN6 Qff Qlg Qdp Qb0Y Qc9 QMu Qpp QOT QOl Qd8 QbA QN5 QrD Qjs.
Import QcZw Qcal Qqb Qkq Qvf Qr6 QuS QrS Qb9 Qcam Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QBH QuM Q5E QeE Qqw Qnp QaA Qb6 Qfo Q8N QbT Qar Qdz Qca Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qe9 QhQ QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid QWA QcTb Qu6 QfO Qcbe Qcbb Qcbc Qcbd QdW Qlz QmA QdB Qcbg Qcc4 Qm4.
Import QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Q80 Qmm Qls Qca7 QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI QcYv QYw QnM QYl QcTZ QHB QT9 Qcd8 Qu5 QBx QcP7 QJL Qwe QlT QjT Qja.
Import Qmh.
Import QMs Qk1 QOq QtU Qw3 Qg2 QgE QPW Qui QJm Qbe Q1t Qil QbNv Qmv QLN Qut Qxv QgP.
Import QQ1 Q9P QbM4 Q6f Qi0 QZp QkT QoB.
Import QPQ QCZ Q7r Q9O Qm5 QaD Qa6 Q43 QdC Qaz Qbv Q1Y Qn5 Q95 QzQ QAZ Qcy QQd Q4w.
Import QXI Qq1 QdT QbDU QbAX QbAU QjM Qfb QbAW Qb4 Qq5.
Import QjA SiteTracker.
Import Q1j QYG Qw2 QlO QcA QdN QW1 Qj4 Q8X QbQ0 QMi.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci QaP QaU Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QjG QjW QNz Q6g Qiz QqU.
Import QDl Q14 Q2g QVu.
Import QbS QbDl QT8.
Import QGX Qrg Qw4 Qxb Qd2 QnZ QBs QHE QNk QBe Qt2 Qgx QLg.
Import QHF QOX Q4h Qkf QKF QVP QAO Q83 QBh Qjc QTP Qf9 QBl QbDc Qjo QpS Qi1 QCU Q3p QbDd QbDe QbDf QQ5 QbDg QbDj.
Import Q0t.
Import QbPU Qxu QGd QrM QbPj Q7n QbQ1.
Import QwX Qvp Qrk Qyu QmZ Qer Q2D QbPZ QbPa QbPb Qv5 QkD QbPY Qia Qjd Qjj Qjv QrW Qet Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF Qh6 QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs QQv Qmy QmL Qw7 QqG QNJ QNZ Q8I QoG Qd5 Qey.
Import Qo5 Qc8 Qrv Qeh Q2E Qcg Qn4 Qvz QvN Qh4 QAF QMZ QuG Qzh Qno Qqn QJg QkK QqD QIY QFV QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QsR Qqd Qoe.
Import QpU.
Import Qhi.
Import Qpz Qcc QCO Qjr QbX Qrx Qcv QNY QO7 QdZ Qk9 Qfq QaF Qdv QJE QVH QBF Q9t QUJ QoR Qhr QcW Qv3 QdY QeF Qei Qbn QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi QpL Qgk QhO Qxd QBX Qmt QiO Qom QqV Ql8 Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf QcH Qe8 QkU Qth QuB QC3 QDj QgQ Qgp QiW QbD QnT QbG QCz Qqi QtM QEK QDQ QCL QbY Qo1 Qkl Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qas Qa3 Qfh Qcp QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy.
Import QHd QjI Qf1 QBP Qpa Qk7 Qbp QkI QE0 QbU Qpg QEk Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw Qdb Qbx.
Import QFm QdM QqB Qab QmX Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN Qto QwF QbM Qa1 QfN Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 Q5Y Qct.
Import QaF4 QjO Qow Qc7 QlN Qbt QV2 Qdu Q8a.
Import QeM QnP Qdk QbH.
Import Qf4 QlR QhW Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QfI Qj9 QdP QcX Qmb Qah Qji.
Import Qfv Qpd Qo7 Qn8.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import QnL QoC Qp9 Qo2 QaN Ql4 QoK Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco QfX Qsc Qkp QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR Qba QyB QxU QbE Qy6 QzU QAE Qio QbB QdU Qs0 Qpb QaO QcZ QkY QjU Quc QeY QiY Qzz Qe3 Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf Qv9.
Import QWv Qaf Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qdj QaK QVO QcP Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr QaG QaL Qat QaE QhK QaY QaH QY QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS Qmz Qae3 QZ1 Qix Qvo QcJ Qde Qac QbZ Qxp Qa0.
Import FrameIterationWork QnJ.
Import QJ Qaa QbJ Qbc QzX Qai QaV Qau Qox Q4N Qcw QcM Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK Qlr QEN QC2 QPT Qe7 Qby Qcx QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QCq QVi QC5 QAa QVv.
Import QbQ4 Qpy Qnk Qce Q9J Q9K Qad Qae Qe0 QMT QtV Q9Y QRU Qak QWe Quh Qb3x Qb3y QiR QaR Qcr QeN Qvd Qbo QoF QaJ Qj2 QCx Qtm QbCX QR8 Qes Qqy Qh5 Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM QaZ Qgd QYr Q0M Q1b Qact QQV Qzq.
Import BBPc QzT Qzq Qtm Qj2.
Import QT8 QCq Qcw QcM.
Import Qr9 QbQ5.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QiR Qsm QbQ9 Qso QbQA QiC Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN QTy Qoo QZ5.
Import QKF QagN QaqQ Qut QaqS QadR QadQ Qa9P.
Import Qx9 QW2 QV5 QIT QGE QBq QpL QPz QJw Qwx QxA.
Import QIe QNw Qcs Qi3 Qj1 QfR QcU QkW QWy QbRJ QBx QbRK Qch QAP Qyu Qh4 Qiq Qns QlL Qdm Qbz QaX QaM QDm QET QaKA QDn QX0 QfZ QtU Qiz Qmh QjG QxY QkF.
Import QYC Qk5 QQJ QFf Qgp.
Import Q1I Qno.
Import Q3f Q0L QQp Q2Z QOV Q3I Q2f QbH QYT QYE.
Import QBW QwF Qsk Qx3 QG3 Qvz Qfe Qto QCo QCp QFH QGK Qju Qyi QiD Qde.
Import QGW QIN QzM QxC QqB QdM.
Import Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd Q2V QJ2 QLs Q3o QTt QnO Q36 QaS QmI QZb Q3O QyQ Q0k Q4l QYV QLN QT5 QDA QLO Qf7 Q2l.
Import QdE QQR QSA QmH QVr QVA QSJ QVI QSC QAF QBe Qt2 Qi1 QpS QBs QoS Qgq Qqy QzV QuG Q8s.
Import Qwe QlT QjT Qja QcM Qrk QXM QYX QAw Qh5 Qkf Qqn QH8 Qrz Qyx QqY Qaya QaMh QTD QWx QTn QakK QRG QNS QvL QRa QQz QDb QDC QSO Q9L QSN Qkt QsL Qwt.
Import QXc Qzh QbDZ QbbU Qwc QbNo Qbrd Qbfx QbiG QU4 QUG QQ4 QB4 Qbre QyS QBr Q8W Qbrt.
Import Q49 Q6j QEM QbA3 QbA0 QzS QAT Q87 QRV Q2k QPR Qzg Qs5 QiJ Q9m Q3X Qy7 QbQl QLT Qbf QeZ QKv QkL QiM Qdb Qte QuH QcW QjB Qbx Qkq QON QAa Qqu Qi4 Qiu Qmf QC1 QzI QZY Qwd Qkd Qqv QW6 Q46 Qr1 QwN Qwk QKY QVo QBo Qgd Qj2 Qe7 QtV QbO Quh QUU Qwo.
Import Q1Z BBCopy.
Import QRZ Qyw Qyh QVG QP7 QpY Qkx.
Import Qpi Qnm Qcx QgB Q4S QrR QpP Qsi QeI Qgl QaI Ql9 QkC Qas QVx Qgv Qjh Qfa Qh8 Qjt Qb0 QjX QdV QZm QGf QGC QUf QLP Q1P QfL QnE.
Import Qnk BBPc Q47 Q48 QpM Qm9 Qxu QP3 QZL QzT Qcr Qt3 QpF Qh9 QeX Qoz Qi8 QRe QMD QUB Q5w.
Import Qbrq Qv7 Qkv Q8Q QVb QwH QbQP Qa9c Qbri Qyk Q2w QAo Qbrj Qd5 QbV Qjo Qvo QGD QGh.
Import QbN Qbr Qai QbE Qmn QVy QgO QjL Qc8 QL5 QgM QV3 Qck Qjw Qgg Qc6 Qdn Qjm QWd Qda QAl Qvg QmJ QcH QyE Qaj Qav QXk Qo9 QiV Qe9 QvC Qeg Qmi QNF QJ6 QyM Qn3 QXd Q5z QdG Qdj QrE QSW QbQ QPP QrL QTo QTu QFj Qga QC0 Q2d Qfv Qaad Qkr QbB Qbj QMr Qof QiH QgG QPk QZ8 Qt4 QCe Qbm Qpm QdI Qabx QcQ QeW QWJ QcC QqE Qly QhO QgH Qdy Qa3 QaW Qb3 Qaq QAI Q68 Qcp QhF Qacy QeQ Qbh QkA QDx Qd2 QGi QBK QaL Qpj Q7U QN4 QUS QdR QRo QaG.
Import Qcd9 Qb8a QcdA QOx Qb8Z QbQO Ql8 Q7R Q6C QHM Q19 Qan Qbg2 Qbrv Qbrk Qbrl Qui.
Import QpU QJv QcJ.
Import Qbrf Qbrg Qbfy Q8Z QbiE QU6 Q96 QbP QfQ QbK QnW QJE QbQz QNY Qb9u QVl QcZe QcZf QeN Qa8 Qf9 Qd3 QcZd QcZi QmG Qv3 Qrq QxF QQ3 QoT Qce Qxb QUT QbbT Qbru Qbrh QcZj Qbfz QcQj QbS QbQE Q7h Q5v Qb6 QHf Qqz Qb5 QcZ QcZg QcQ9 Qkk Q7j QcQX QcQa Q8O QcQA Q23 Qaz Qcu Qfq QRr Qku QaQ Q4z QjO QQX Q8z QZI QdT Qet Qew Qfw QvT QQ9 Qcc Qxw QiF Qoj QOP Q74 QdN QhC QpQ QxL QRO QQk QHa QDg QoF QaD QkZ Qar QaH QPY Qb5F Q9M QO9 QgQ QYh Q42 Qby Q9v Qb5G Qb5H QAv QOw QcX QaN QbDB Qci Q6h Q8H Qpz Qjr QaO Q5L QAf Qi7 Qjx.
Import Qc0 ProtectedGlobal.
Import Qdv Qf5 Qkz QkM QdH Qe0 Qa6 Qe5 Qlv Qka QdZ.
Import Quq Qgk QjV QkX QkP Qa2 Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg QqR QoI QhN QsH QsE Qfb Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QcY QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QqX Qbt Qd0 QsA.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv Q91 Q76 Q86 QMF QhC QQ9.
Import QbQY QQz QPa.
Import QSO QDC QBr Qd3 Qql QRa QFp Qmd Qi3 QfE Qcn QaS QIj.
Import QkP Qc0 Qdv Qlv Qf5 QjV QeF Qki Qka QkX QdZ QiX.
Import Quq Qqe Qum RunInvCont.
Import Qot Qux Qh7 Qtw.
Import QE6 QBS QbN QFC Qdx QcG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 QaM Qvu Qbj Quf Qdn Qiw QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qrh QfZ Qdq QfC QEu QDW QbC QgP QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qtq Qzk QDq Qii QEo QER QHe Qdr Qgd Qs0 Qpb Qpx QkY QbY Qmy Qd5 QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qv9.
Import QA2 QA5 QEW QGv QGQ LowCells QGU QGV QGw QGB QiZ.
Import QFU QG4 QFL QiV QA9 QHv Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qb1 Qaz QgK Qfc Qkh QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog QiS QCP Qwt QDa Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qda Qfy Qf2 Qa4 QcU QbQ QdQ QeK Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx Qg9 QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qgc Qgn Qj5 QgN QlU QdD Qu7 QH5 Qob QHA Qwr Qh2 QH3 QIF QIQ QIC QJI QKg QI5 QJT QJV QKh QJW QKr Qm2 QKz QJU QKf QKn Qmv QJG QJF QKe QiW Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QdP Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll Qy4 QjL Qxe Qx6 QfR QyB QxU Qy6 QzU QAE QIJ QIO QIV QkU QIP QJn QKo QiT QJY QKx Qb4 QgE Qfe Qc5 QcH QlW Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QJo QIR Qqj QKt QfK Qyv Qua QKW QJZ QJf QIt QIb QHC QGP QHY QtQ QoM QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK QjC QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qnt Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QA3 QDH QDY QDZ QD8 QDy QDz QK4.
Import Qyl QxM Qxj QuX QGj QLd QKQ Qqp Qow QqO QKA QEZ QGJ QKu QLl QxV QIv QoJ QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QAf QLh QLp QJ0 QLw QE5 QLA QLq Qkw Qdi Qph Qs1 Qnl QdO QlC Qeo Qef QqF.
Import QA1 Qi6 QdI Qj0.
Import Qcd QpB Qan Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR QmI Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QdH QbU Qbk QdL Qi7 Qjx.
Import QgA Qlk Qa2 QaL QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qo3.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qdu Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qau Qaw Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qd0 QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu.
Import QNS QPY Qv3 QpU SiteTracker QbQJ Qcx QcY ProtectedGlobal.
Import QaP QWy QIe QbK QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbI QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdE QdV QHQ Qrg Qwj Qtm QaI Qk3 Qcl QaT QcP QbE Qrv Qax QPM QdM QQh QhF QAJ.
Import QDx Qew Qfw QdR.
Import Qc8 Qch Qsa Qav.
Import Q77 Qbg Qbn QOx QHM Qae Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq QaV QbQr QbQt Q2W Qu1 Qns Qab QaJ Qdm Qbz Qaj QpK Qqa Qag Qcc QkA QP1 Qyu QaJu QlL QU Qvt.
Import QbL Qpj QdA QLf Qcs QLb QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QdU QxW Qam Qx5 Qgw Qah QET QN8 QbD.
Import Qpz Qbt QbX Qrx QDm Qkf QSk QCO QadL QaU Qja QbG Qay Qde Qac QaC QbJ Qe5 QdY QnJ Qje Qeh Qpy Qy7 QbZ Qat QaE QoR QL2 Qa0 QaX Qiq QN9 QmY QhU Qhr QIq QT QY0 QlJ QqJ QwG Qkx QBK Qaf QaMf QxF QbQu QN4 QXc QQ Qbf QaO Qak QaG QqD QyS Qjr Qci QzE Qcv QFz Qxd QtW QaZ QJK QtU Qc7 QJA Qby QjT QZ5 QcM Qcg QiD QzV Qwe Q3g QbKp QjO QRo Q6j QcdB QcdC Qbl Qh5 QZ QbO QpS Qjo Qf9 Qi1 QbrK Qnc QfP QcZ QxY QbrL Qqz Qap Qad Qb0 Qqy Qce.
Import Qfr Qdb QY Qgq QcW FrameIterationWork Qba QbV QaF Qbx Qa1 QaK QJ Qa8.
Import QbrM Qsd Q49 QHt Qv7 Q33 Qey Qul Qzu Q0u Qai Qej Qer QdF Qh6 Qaa QN QZK Qwm QBb QjE QG Qh9 QlA.
Import QrM Qag QbY Qc7 Qci QdM Qd5 Qcc QjA QlN QjW QmZ QqP Qiz QoB Qrd QbG QaU QbS QnA Qdj Qk1 Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qh6 Qmh Qil Qb4 QmL Qct Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qta Que QjE QvH Qu9 QpF Qh9 Quj Qvn Qve QtY QvK QvM QvO Qre QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP.
Import Qs8.
Import QU Qar QG QN QaK QJ.
Import FrameIterationWork.
Import Qbk Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qdb QjD QnE Qnc QfP QgR.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD Qkv QvX QvY.
Import Qi4 QBb Q0J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QkQ QkF QmO Qb2 Qul Qvp QY QcdD Qjd Qca Qdp Qte QuH Qex Qb5i Qzu QPI Qet QjB Qch QaN Qjv QpE QfW Qjj QoO Qqt QxT Qv5 Qia Qwm QjE QwX Qqu QvN Qae QmX Qt3 Qh9 Q66 QcHP QCj QqZ QSM Qam Qbf Qcdk QQN QCR QOe QlA Qa4 QHr QiB.
Import QcJa QcJT Qcdu Qcdm Q7C Q81 Qyb QUW QXW Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp.
Import QcYa Qav QbK QpG QON Qfo.
Import QaA Qey QfL QiE Qar Qb5 Qhr QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qh6 Qah QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qaz Qcu.
Import QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW Qcb QKC Qoq QJd QsJ QvZ Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY QcZJ QbV Qie QcVK QtC QZe QeN QjT Qcv Qiq QJ QoR Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qr6 Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus.
Import panSem.
Import QBT Qanx QBL QhL Qb7 Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Qlg QgT Q9w Qgo QmU QT9 QcoJ Qcd8 QYy QaK Qb2 Q5F QRI QLK.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QaB QbXK QcBt Qc2z Qdw QTZ Qb2 QbWe QbW QT Qag QU QcdD Qca Qdp Qav QJi QJp QpT Qur Qan QIL Qaj QaM QwI Qex Qa7 Qb7 QcHI QQ QWS QMy QpE Qab Qai Qaf QJ QoO Qac Qqt QXD Qaa QN QG Qaz Qbv QcHL QcHP QSM Qam Qlg Q81 QTK Q62 QND Qc2y Q4F QGe QcHD QlA Qcdv QY QiB QHr Qa4 Qzw Qcdz Qcdy QeT QXW Qcb QaiD Q7C QcC6 QUW QCJ Q6S.
Import panSem.
Import QmU QT9 QcoJ Q5F Q6S QTK QNx QcoK QcoL QcoM QkI.
Import panSem.
Import panSem.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qmm QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QoY Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qn7 Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qce3 QnM Qqw QLD Qnp QeE QZ3 QaK QaF QwI QcoQ Qb1N QBL QfJ QND QcoR Q1C QRp Qcov Qu2 QcpJ.
Import panSem.
Import Qtt Qcop.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
 
Import Qc5Z.
Definition YlL(start:state 64 HostMemory.HostMemory)(bo pl bs cell:word 64):=exists b,reached QG.entry_call start YaV b/\Ya b(strlit "pl")pl/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\w2n YG<=w2n pl/\
w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo.
 
Definition YmZ(start:state 64 HostMemory.HostMemory)lower:=forall bo arr pl rows n bs cell sys fin rv,YlL start bo pl bs cell ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YoA start sys bo arr pl rows n bs cell ->
(forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgR pl bo a ->memory t a=memory s a) /\
YPR sys fin rv bs pl rows n bo arr cell/\Yj2Y start sys bs arr/\YcG fin bs/\
Yj4A sys bs arr/\Y2I start sys fin pl bs.
 
Definition YJY(start:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:=YlL start bo pl bs cell/\
exists b,reached QG.entry_call start YaV b/\YbR b bo arr pl rows n bs cell.
Definition YfQ(start:state 64 HostMemory.HostMemory)lower:=forall bo arr pl rows n bs cell en last v,YJY start bo arr pl rows n bs cell ->reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->count_state start last bo arr pl rows n bs cell.
Theorem Yj5S input ctxt s0 k b h args en sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YmZ start lower ->YfQ start lower ->reached QG.entry_call start YaV b ->reached QG.entry_call start Yjs h ->QUW.history_cache_origin b h args ->YyB args h en ->reached QG.entry_call start body en ->reached QG.entry_call start body sys ->lower<=clock sys ->Y2L args h YhQ en sys ->Yj1f start sys.
Proof.
intros D start U P Systems Txs Rb Rh Origin Entry Ren Rsys Cut(rv&mid&t&Run&Frame&Clock&Tail&Path).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _ Path)as Tt;pose proof(evaluate_clock _ _ _ _ Run)as Tr.
assert(Tmid:lower<=clock mid)by lia.
destruct(Yj5R input ctxt s0 k b h args en lower D U P Rb Origin Entry Ren ltac:(lia)(Y6o en mid rv(YP _ _(proj1 M)_ _ Ren)Run))as(bo&arr&pl&rows&n&bs&cell&Pl&Ws&Bs&Sw&Low&KeyLo&BoLo&Sponge&BeaconCatalog& (St&Zero)).
destruct(Yejb input ctxt s0 k b sys lower cell bs D Rb Rsys Cut U P Ws Bs)as(_&_&nib&Nib&NibC).
assert(Tb:lower<=clock b).
{ destruct Origin as(_&_&z&RunB&Thz&_);pose proof(evaluate_clock _ _ _ _ RunB).
destruct Entry as(vs&fn&ls&rt&_&_& ->);change(clock mid<=clock h-1)in Tr;lia. }
destruct(Yqa input ctxt s0 k b lower D U P Tb Rb)as(pl0&_&_&_&_&Order&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Places:YlL start bo pl bs cell)by(exists b;exact(conj Rb(conj Pl(conj Ws(conj Bs(conj Sw(conj Low(conj SpPl(conj KeyLo BoLo)))))))) ).
assert(Step:forall q fin v,reached QG.entry_call start body q ->evaluate(body,q)=(Some(panSem.Return v),fin) ->lower<=clock fin ->YoA start q bo arr pl rows n bs cell ->YoA start fin bo arr pl rows n bs cell/\Yj fin bo 64=Yj q bo 64).
{ intros q fin v Rq Rv Tq Sq.
destruct(Systems bo arr pl rows n bs cell q fin v Places Rq Rv Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
exact(Yj4D input ctxt s0 k b q fin v lower bs pl rows n bo arr cell D U P Rb Pl Rq Rv Tq Sponge Low KeyLo
Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq))). }
destruct(Step en mid rv Ren Run Tmid St)as(Smid&Zmid).
assert(Rt:reached QG.entry_call start YhQ t).
{ refine(Yn _ _ _ _ _ _ Rh _);change Yjs with(Seq Ygx YhQ).
rewrite(proj1(proj2 Origin));exact Tail. }
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Run(path_mapped _ _ _ _ M Ren)).
assert(Ct:count_state start t bo arr pl rows n bs cell).
{ split;[exact(Yj4E start mid t bo arr pl rows n bs cell KeyLo Mm Frame Smid)|].
change(Yj(Yl t)bo 64=panSem.Word(n2w 0));rewrite Frame.
exact(eq_trans Zmid Zero). }
destruct(Yj4x input ctxt s0 k t sys lower bo arr pl rows n bs cell D U P KeyLo Sw Low SpPl BoLo(ex_intro _ nib(conj Nib(conj NibC(Order nib Nib))))
(fun u v r At Ev T C=>Txs bo arr pl rows n bs cell u v r(conj Places(ex_intro _ b(conj Rb BeaconCatalog)))At Ev T C)Cut Rt Path(Yj2W start b t pl M Rb Pl Rt)Ct)as(w&Rw&Pw&Cw).
destruct(Yj4y start w sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _ M Rw)Pw Cw)as(q&Rq&Pq& (Sq&Zq)).
pose proof(Yn _ _ _ _ _ _ Rw Rq)as Rootq.
assert(Last:YoA start sys bo arr pl rows n bs cell).
{ refine(Yj4j input ctxt s0 k q sys lower bo arr pl rows n bs cell D Rootq Pq Cut U P SpPl Order Low KeyLo _ Zq Sq).
intros cap checked e fin v Small At Visit Ev Te(idx&Bound&Out)Se.
destruct(Step e fin v(Yn _ _ _ _ _ _ At Visit)Ev Te Se)as(Sf&Gf).
split;[exists idx;split;[exact Bound|]|exact Sf].
exact(YQx fin bo arr pl rows n bs cell idx(proj1(proj1 Sf))(eq_trans Gf(Yefq e bo arr idx Out))). }
destruct Last as((Cat&Cache&Link&Seed&_) &_).
split;[|split;[exact Seed|]].
- exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact Low|]]]].
intros b2 pl2 B2 Pl2;pose proof(YfH start b b2(proj1 M)Rb B2)as<-.
unfold Ya in Pl,Pl2;rewrite Pl in Pl2;injection Pl2 as E;exact(eq_sym E).
- intros bs1 Bs1;pose proof(proj1(proj1 Cat))as Bs2;rewrite Bs2 in Bs1;injection Bs1 as<-;exact Link.
Qed.
 
End Qj6.
Module Q0K.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB.
Import QTl QvE.
Import QAV Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Local Example receipt_invoke_path:prefix_target Ym6[]Yai=Some YcP.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh guestAst Ybf Ytr.
Import HostMemory.
Import QjF QeT Qac QpE Qaa.
Local Example wrapper_lookup:FLOOKUP Yh(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qj6 Qu2 QbP Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_count_keys:List.forallb(fun k=>List.forallb(Qag.entry_ok k YekC)(functions guestAst) &&keeps_key k YekC YGP)
(strlit "heap_ptr"::strlit "ws"::Yag true::YhC)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma Yj5T(start s t:S)bo arr pl rows n bs cell r:mapped s ->w2n bs+80<=w2n bo ->w2n bs+80<=w2n(YE bs) ->evaluate(YGP,s)=(r,t) ->count_state start s bo arr pl rows n bs cell ->count_state start t bo arr pl rows n bs cell.
Proof.
intros M Bound Key Run C.
assert(Keys:forall k,List.In k(strlit "heap_ptr"::strlit "ws"::Yag true::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k InK;pose proof release_count_keys as G;rewrite List.forallb_forall in G.
specialize(G k InK);apply Bool.andb_true_iff in G as(Closed&Safe).
exact(Yar k YekC Closed(YGP,s)(proj1 M)Safe r t Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yj4q start bo arr pl rows n bs cell Bound Key s C)as(hp&H&Hi&_).
refine(Yj4p start bo arr pl rows n bs cell Bound Key s t hp hp M H _(conj(N.le_refl _)Hi)(fun A=>A)Dom Byte _(fun k InK=>Keys k(or_intror InK))C).
- unfold Yo;rewrite(Keys _(or_introl eq_refl));exact H.
- intros a _ _ _;exact(YekD s t r(YiE a(memory s a))(proj1 M)Run eq_refl).
Qed.
 
Definition Yj5U(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YJY start bo arr pl rows n bs cell ->reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path Ym6 YcP site Yai en ->reached Yai en YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yai en Yeu caller ->evaluate(Yeu,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yeu caller Ybm u ->evaluate(Ybm,u)=(None,mark) ->lower<=clock mark ->
(exists cut,evaluate(Yb4,caller)=(None,cut) /\Yl cut=Yl u/\clock cut=clock u) ->count_state start mark bo arr pl rows n bs cell.
Theorem Yj5V(start:S)lower:mapped start ->Yj5U start lower ->YfQ start lower.
Proof.
intros M Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C.
pose proof(proj1 Places)as(b&_&_&_&_&_&_&_&Key&Bound).
destruct(YgK _ _ _ _ receipt_invoke_path _ _ _ _ _(reached_root Yai en)Tx)as(site&exit0&Trail&Seen&_&Return).
destruct(YjU _ _ _ _ _ Trail _ _ Return)as(final&E&Eq).
rewrite Tx in E;injection E as<-.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Seen Return)as(vs&pc&ls&rt&val&mid&z&Args&Look&Before&Body&After&End&Frame&_).
assert(Tz:lower<=clock z)by(pose proof(Ya6 _ _ _ _ _ _ _ _ After Tx End);lia).
pose proof(evaluate_clock _ _ _ _ End)as Tmid.
change(clock z<=clock mid)in Tmid.
pose proof(evaluate_clock _ _ _ _ Body)as Tsite;change(clock mid<=clock site-1)in Tsite.
assert(Tick:clock site<>0).
{ intro Zero;unfold YcP in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return.
rewrite Args,Look,Zero in Return;discriminate Return. }
pose proof Look as L;unfold lookup_code in L.
rewrite(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R Seen)),wrapper_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Enter:QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One)by(exists vs;exact(conj Args(conj Look Tick))).
set(caller:=set_var(strlit "out")val(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ R After))as Mc.
assert(Mz:mapped z)by exact(YQ _ _ _ _ End Mc).
refine(count_frame start bo arr pl rows n bs cell Bound Key z fin Mz(eq_trans Eq Frame)_).
pose proof End as Full;rewrite message_settlement_site in Full.
destruct(YgK _ _ _ _ YatM _ _ _ _ _(reached_root _ caller)Full)as(u&last&Way&At&_&Suffix).
destruct(YjU _ _ _ _ _ Way _ _ Suffix)as(done&E2&F2);rewrite Full in E2;injection E2 as<-.
destruct(YaD merge_call YGP u last rv eq_refl Suffix)as(mark&Call&Tail).
assert(Here:reached Yeu caller Ybm u)by(rewrite message_settlement_site;eapply reached_child;[exact At|apply seq_left_run]).
change(evaluate(Ybm,u)=(None,mark))in Call.
pose proof(YaO _ _ _ _ Here)as Exit;rewrite End,Call in Exit;cbn[snd]in Exit.
pose proof(YQ _ _ _ _ Call(path_mapped _ _ _ _ Mc Here))as Mm.
refine(count_frame start bo arr pl rows n bs cell Bound Key last z(YQ _ _ _ _ Tail Mm)F2 _).
refine(Yj5T start mark last bo arr pl rows n bs cell _ Mm Bound Key Tail _).
refine(Steps bo arr pl rows n bs cell en fin rv Places R Tx Cut C site ls mid val caller z
Trail Seen Enter Body ltac:(lia)eq_refl After End Tz u mark Here Call ltac:(lia)_).
destruct(Yz0 _ _ _ _ _ Way)as(cut&Prefix&Same).
destruct(YBb _ _ _ _ _ Way)as(other&Other&Time).
rewrite Prefix in Other;injection Other as<-.
exists cut;exact(conj Prefix(conj Same Time)).
Qed.
End Q0K.
Module QXz.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB.
Import QTl QvE.
Import QAV Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8.
 
Lemma Yj5W(start sys:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->count_state start sys bo arr pl rows n bs cell ->exists buf v prev inner hp registry regions private,Yix8 sys bs arr buf v prev inner hp registry regions private/\
YiK bs buf prev/\
Yih sys(YcS(YhZ sys)) /\
(forall tx,(forall h,Yo sys h ->w2n h<=w2n tx) ->forall packet,YmP bs arr tx packet prev).
Proof.
intros M B Root(((Cat&Entry&Linked&Reads&Order) &Arch&Addr) &Count).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ change Yai with(Seq Qc2.fresh_tx_call(Ydg false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start sys Qc2.fresh_tx_call M B eq_refl Fresh)as(top&Pt&_&Hi&Al).
destruct Cat as((_&Low&Before&_) &_& (h&log&buf&items&index&_&_&K&_) &_).
destruct(Yix9 sys bs arr buf(Arch top Pt Al)K)as(v&prev&inner&hp&registry&regions&private&Saved).
pose proof Saved as(_&_&_&Live&_).
exists buf,v,prev,inner,hp,registry,regions,private.
refine(conj Saved(conj(Order buf K v prev Live)(conj Reads _))).
intros tx Limit packet c k Seg.
destruct Entry as(h0&world&item&H& (Base&_) &Witness&_&Layout).
destruct Live as(h1&H1&_&_&_&Witness1).
pose proof(YiPy sys h0 h1 world v item prev Witness Witness1)as E;subst item.
destruct(Layout c k Seg)as[Old|[New _]];[now left|right;left].
split;[exact New|].
refine(N.le_trans _ _ _ _(Limit h0 H)).
exact(proj2(proj2(Yk3 sys h0 world prev(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Base)Witness c k(or_intror Seg)))).
Qed.
End QXz.
Module QcpK.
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
Import extra.
Import HostMemory.
Import Qij QcI QbmB Qbli Qag FrameIterationWork Qba QcM Qbx Qa1 QQ Qab Qpf QN Qaq Qas Qae.
Import QcTr QeT QfM QcF Qb9 Qfh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qr4.
Import lemmas.
 
Theorem Yj5X(head:S)lower tx packet old(boundary:word 64):mapped head ->w2n boundary<=w2n packet+96 ->
(exists ws,YbX head tx ws old) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->exists ws item,YaC x ws item) ->YiPx head lower packet ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,YaC x ws item ->YpP boundary old item.
Proof.
intros M C(w0&First)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(YiPy head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Yck head a P))as Ma.
pose proof(Yar _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y7f a b ws(Yx item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+pose proof(YgxO a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
 
Theorem Yj5Y(sys head x en:S)lower tx packet(stop:word 64)v prev:mapped head ->96<=w2n stop-w2n packet ->YaC sys v prev ->
(exists w old,YaC sys w old/\YbX head tx w old) ->
(forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->lower<clock y ->exists ws item,YaC y ws item) ->YiPx head lower packet ->Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->
(forall w q,YaC en w q ->YaC x w q) ->exists boundary,w2n packet+96<=w2n boundary/\
forall w q,YaC en w q ->YpP boundary prev q.
Proof.
intros M Size Live(w&old&Prior&Seed)Ready Grow Pr On Lt Back.
destruct(live_cache_unique sys v prev w old Live Prior)as(-> & ->).
pose proof(w2n_lt stop).
set(boundary:=n2w(w2n packet+96):word 64).
assert(E:w2n boundary=w2n packet+96)by(unfold boundary;rewrite w2n_n2w,N.mod_small;lia).
exists boundary;split;[lia|].
intros ws item Final.
exact(Yj5X head lower tx packet prev boundary M ltac:(lia)
(ex_intro _ v Seed)Ready Grow x Pr On Lt ws item(Back ws item Final)).
Qed.
End QcpK.
Module QcpL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcI QfL Qbli QY QaJ QcW FrameIterationWork QbZ Qak QcM Qab QaE Qcr Qm9 Qac Q0Y Qpf QcVK Qas Qat Qae.
Import Qan Qba QaD Qbx Qa1 QQ QaK Qcg Qai QJ QcYw QrJ QcYy QcYz Qov Qiu Qie QtC QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QtS Q7i QuZ.
Import Qwf QcpK QrC Qe9 QaS QcF QfM Qfm Qid QkF Qzt QbV.
 
Lemma Yj5Z(start x:S)bs pl rows n bo arr tx log buf msg fence first:Yro start bs pl rows n bo arr tx log buf msg fence first x ->exists w item,YaC x w item.
Proof.
intros(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_&_&_&Chains).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Chains ev rec tail(conj E(conj Cur Spill)))as((w&item&_&_&Cache&_) &_).
exists w,item;exact Cache.
Qed.
Definition Yj5a(sys en:S) (packet:word 64):=exists boundary,w2n packet+96<=w2n boundary/\
forall v prev,YaC sys v prev ->forall w q,YaC en w q ->YpP boundary prev q.
 
Theorem Yj5b input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj5 head lower Live ->YiUe head(lower+1+1)Live ->YiZw start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x ->Yro start bs pl rows n bo arr tx log buf msg fence first x) ->forall(sys after last en:S)packet(stop:word 64),code after=Yh ->YaJ(w2n packet+96)(globals after) ->reached Yay after driver head ->96<=w2n stop-w2n packet ->
(exists h w old,YaC sys w old/\YbX head h w old) ->live_history Live head last ->Yam Yap last=true ->lower<clock last ->
(forall w q,YaC en w q ->YaC last w q) ->Yj5a sys en packet.
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads
sys after last en packet stop Code Room Path Size(h&w&old&Prior&Seed)Past On Time Back.
pose proof(Yiej input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D M Site U P Front Before After Fuel Buff Writers Heads last Past Time)as Moves.
pose proof(Yibq after head _ packet Code Room Path Moves)as Grow.
assert(Ready:forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->clock last-1<clock y ->exists ws item,YaC y ws item).
{ intros y Pr Again T.
exact(Yj5Z start y bs pl rows n bo arr tx log buf msg fence first(Heads y Pr Again ltac:(lia)(Yibz Live head last Past y Pr ltac:(lia)))). }
destruct(Yj5Y sys head last en(clock last-1)h packet stop w old(path_mapped _ _ _ _ M Site)Size Prior(ex_intro _ w(ex_intro _ old(conj Prior Seed)))Ready Grow(YTH Live head last Past)On ltac:(lia)Back)as(boundary&Top&Step).
exists boundary;split;[exact Top|].
intros v prev Cache.
destruct(live_cache_unique sys v prev w old Cache Prior)as(-> & ->);exact Step.
Qed.
End QcpL.
Module Q3k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Qaz Q2r QGH Qzj QF5.
Definition Yj5c {F}(s:state 64 F)(hp bs arr:word 64)cell directory parts records zones keybuf floor:=YcM s hp directory parts records zones/\
Y2R s hp bs parts records zones/\
Ywb directory records zones floor/\w2n arr+128<=floor<=w2n hp/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(YE bs)+64<=w2n arr+128/\
Ycx parts records zones bs 80/\
Ycx parts records zones cell 8/\
Ycx parts records zones keybuf 64/\
Ycx parts records zones(YE bs)52.
Theorem Yj5d {F}(s t:state 64 F)bo arr pl rows n bs cell hp top directory parts records zones keybuf floor:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,YB bs 80 a ->memory t a=memory s a) ->
(forall log buf items,YdQ s hp(YDn bs pl rows n log bo arr buf)items ->List.Forall2(YaR s bs)(block_rows++[YaF])items ->forall q,List.In q items ->YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q)) ->YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall tab,Yj s bs 72=Word tab ->forall a,YaB s hp(Ymt tab a) ->forall b len,YZ(Ymt tab a)b len ->forall x,YB b len x ->memory t x=memory s x) ->Yj5c s hp bs arr cell directory parts records zones keybuf floor ->
(forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab(Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg)DirWords Keys(Payload& (idx&Journal) &Index&_).
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold YhC;cbn[List.In];tauto.
destruct(Yefr s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(Yeft s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yps s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact DirWords.
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold YhC;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q3k.
Module Qzs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition outside_regions(V:word 64->N->Prop)(hp a:word 64):=w2n a+8<=w2n hp/\forall b len,V b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.
Definition YKu {F}(s:state 64 F)hp bs(bo arr cell:word 64)(V:word 64->N->Prop):=
(forall b len,V b len ->w2n bo+88<=w2n b) /\
Yuq s bs(fun items=>forall r,List.In r items ->Yaw V r) /\
(forall r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->YaB s hp r ->Yaw V r) /\
exists dir parts records zones buf floor,Yj5c s hp bs arr cell dir parts records zones buf floor/\
forall b len,V b len ->Ycx parts records zones b len.
Lemma Yj5e(parts:word 64->N->Prop)p k c l:YwU parts p k ->(forall b n,parts b n ->YV b n c l) ->YV c l p k.
Proof. intros(b&n&Pb&Lo&Hi)Sep;specialize(Sep b n Pb);unfold YV in*;lia. Qed.
Lemma Yj5f {F}(s:state 64 F)hp dir parts records zones b len q n:YcM s hp dir parts records zones ->Yen s hp dir parts records zones b len ->Ycx parts records zones q n ->YV b len q n.
Proof.
intros Cat J(Cover&Rec&Zone).
destruct J as[J|[(Rr& ->)|(ad&kind&Rr&Slot& ->)]].
- destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(Yj5e parts q n b len Cover _).
intros c l I;destruct(Sep c l I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
- exact(Rec b Rr).
- destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)as(l&d&j&c&A&_&_&_&_&_&_&_& (u&sz&I&Lu&Hu) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind u sz Rr I);unfold YV in*;lia.
Qed.
Lemma contained_outside(V:word 64->N->Prop)hp b len a:
(forall p k,V p k ->YV p k b len) ->YB b len a ->w2n a+8<=w2n hp ->outside_regions V hp a.
Proof.
intros Sep I Low;split;[exact Low|intros p k P;specialize(Sep p k P)].
unfold YV in Sep;unfold YB in I;lia.
Qed.
Theorem Yj5g {F}(s:state 64 F)hp bs pl rows n bo arr cell V:mapped s ->Yo s hp ->YbR s bo arr pl rows n bs cell ->w2n bs+80<=w2n bo ->YKu s hp bs bo arr cell V ->YhrW s hp bs pl rows n bo arr cell(outside_regions V hp).
Proof.
intros M H C Order(Low&Rows&Index&dir&parts&records&zones&buf&floor&W&Protect).
pose proof W as(Dir&Views&Addr&Range&_).
pose proof(Yefw s hp bs pl rows n bo arr cell H C)as Below.
pose proof C as((_&_&P&_) & (idx&h&key&log&hdr&tab&Old&_&_&_&_&_&_&End&_) &Idx&_).
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(PlFit:w2n pl+64<dimword 64)by lia.
assert(Early:forall a,w2n a+8<=w2n bo+88 ->w2n a+8<=w2n hp ->outside_regions V hp a).
{ intros a U B;split;[exact B|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Out:forall off,off=56 \/off=64 ->outside_regions V hp(bo+n2w off)%w).
{ intros off O;apply Early;[destruct O as[->| ->];rewrite Yq by lia;lia|apply Below;now apply read_output]. }
assert(Member:forall log buf0 items,YdQ s hp(YDn bs pl rows n log bo arr buf0)items ->List.Forall2(YaR s bs)(block_rows++[YaF])items ->forall q,List.In q items ->YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->outside_regions V hp a).
{ intros log0 buf0 items Group R q In Ready b len Sg a I.
apply(contained_outside V hp b len a);[|exact I|].
- intros p k In0;exact(Rows hp items R(fun item It=>proj1(proj1 Group item It))q In p k b len In0 Sg).
- apply Below;eapply read_table;[exact Ready|exact Sg|exact I|left;eauto 7]. }
split;[intros a(Bound&_);exact Bound|split;[apply Out;auto|]].
intros t top T Grow D Byte Keep Keys.
apply(Yj5d s t bo arr pl rows n bs cell hp top dir parts records zones buf floor M H T Grow D Byte).
- intros off O;apply Keep;apply Early;[destruct O as[->| ->];rewrite Yq by lia;lia|apply Below;now apply read_payload].
- intros;apply Keep;auto.
- intros a I;apply Keep;apply Early;[unfold YB in I;lia|apply Below;now apply read_block].
- intros;apply Keep;eapply Member;eassumption.
- intros q Name Ready b len Sg a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+intros p k In0;exact(Index q Name Ready p k b len In0 Sg).
+apply Below;eapply read_table;[exact Ready|exact Sg|exact I|right;now left].
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1&log1&buf0&items&r&Old1&_&_&_&_&_&R&Group&_).
unfold Yo in Old1;rewrite H in Old1;injection Old1 as<-.
destruct(Ybn s bs _ items YaF R ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& (Cell&Width&Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:YaB s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:Yx peer=tab0).
{ destruct Cell as(_&X);change(Yj s bs 72=Word(Yx peer))in X;congruence. }
assert(E:Ymt tab0 arrays=peer)by(apply(Ya8 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;apply Keep;exact(Member log1 buf0 items Group R peer In PE b len Sg a I).
- exact W.
- intros b len Piece a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+intros p k In0;pose proof(Yj5f s hp dir parts records zones b len p k Dir Piece(Protect p k In0));unfold YV in*;lia.
+pose proof(Ynk s hp dir parts records zones Dir b len Piece);unfold YB in I;lia.
- exact Keys.
- exact C.
Qed.
End Qzs.
Module Qv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs.
 
Definition YiH(raw rdata:word 64)(rcap:N)(stable sdata:word 64)(scap:N)(b:word 64)(len:N):=
(b=raw/\len=24) \/(b=rdata/\len=8*rcap) \/(b=stable/\len=24) \/(b=sdata/\len=8*scap).
Definition YHW(s:S)(l data:word 64)(count cap:N)(hp:word 64):=Yfg s l data count cap/\0<cap/\count<=cap/\w2n l+24<=w2n data/\
w2n data+8*cap<=w2n hp<=w2n Yz.
 
Definition Y2S(s:S)(hp arr:word 64)(V:word 64->N->Prop):=forall world item,YbX s hp world item ->forall b len,YZ item b len ->w2n arr+128<=w2n b ->forall p k,V p k ->YV p k b len.
Definition Yj5h(s:S)bo arr pl rows n bs:=exists c raw rdata rn rcap stable sdata sn scap hp,let V:=YiH raw rdata rcap stable sdata scap in
Yo s hp/\YbR s bo arr pl rows n bs c/\
Yan s bo 40 raw/\Yan s bo 72 stable/\
YHW s raw rdata rn rcap hp/\YHW s stable sdata sn scap hp/\
YV raw 24 stable 24/\YV rdata(8*rcap)stable 24/\
YKu s hp bs bo arr c V/\Y2S s hp arr V.
Lemma Yj5i(V:word 64->N->Prop)hp a(l data:word 64)cap:outside_regions V hp a ->V l 24 ->V data(8*cap) ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Proof. intros(B&Out)L D;split;[exact B|split;apply Out;assumption]. Qed.
Theorem Yj5j(s:S)bo arr pl rows n bs:mapped s ->w2n bs+80<=w2n bo ->Yj5h s bo arr pl rows n bs ->exists c raw stable read hp,Yhrc s bo arr pl rows n bs c raw stable read/\
Yo s hp/\forall a,Yivi s hp bs pl rows n bo arr a ->read a.
Proof.
intros M Order(c&raw&rdata&rn&rcap&stable&sdata&sn&scap&hp&H&C&SlotR&SlotS&FitR&FitS&Heads&Tail&Reg&Cache).
set(V:=YiH raw rdata rcap stable sdata scap)in*.
pose proof C as(_& (idx&h&key&log&hdr&tab&Old&_&_&_&_&_&_&End&Out&_) &_).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Out as(Bo&_& (q&Ptr&BoHp&_) &_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Reg as(Low&Rows&_).
assert(Early:forall a,w2n a+8<=w2n bo+88 ->outside_regions V hp a).
{ intros a U;split;[lia|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Rh:V raw 24)by(left;auto).
assert(Rd:V rdata(8*rcap))by(right;left;auto).
assert(Sh:V stable 24)by(right;right;left;auto).
assert(Sd:V sdata(8*scap))by(right;right;right;auto).
destruct FitR as(Wr&Pr&Nr&Lr&Er&Limit).
destruct FitS as(Ws&Ps&Ns&Ls&Es&_).
exists c,raw,stable,(outside_regions V hp),hp;split;[|split;[exact H|]].
- split;[|split;[exact SlotS|split]].
+split;[exact Bo|split;[exact SlotR|split;[apply Early;rewrite Yq by lia;lia|split]]].
*exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(Yj5i V hp a raw rdata rcap R Rh Rd).
*exists hp;split;[exact H|exact(Yj5g s hp bs pl rows n bo arr c V M H C Order Reg)].
+exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
pose proof(Low _ _ Rh);pose proof(Low _ _ Rd).
intros a[->|[->|(off&In& ->)]];try(rewrite Yq by lia;repeat split;lia).
unfold YV in Heads,Tail.
destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt sdata);lia);repeat split;lia.
+exists hp,sdata,sn,scap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(Yj5i V hp a stable sdata scap R Sh Sd).
- intros a[R|[R|(world&item&b&len&Live&Seg&High&Word)]].
+destruct R as[a Word|log0 buf items tab0 b len a Group Bind I Seg Word].
*apply Early;unfold YB in Word;lia.
*pose proof(Yde s hp tab0 b len(proj1(proj1 Group tab0 I))Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold YB in Word;lia].
intros p k In0;exact(Rows hp items Bind(fun item It=>proj1(proj1 Group item It))tab0 I p k b len In0 Seg).
+apply Early;lia.
+pose proof(Yde s hp item b len(proj2(proj2(proj2(proj2 Live))))Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold YB in Word;lia].
intros p k In0;exact(Cache world item Live b len Seg High p k In0).
Qed.
Theorem Yj5k(start caller:S)bo arr pl rows n bs:mapped caller ->w2n bs+80<=w2n bo ->
(forall s,caller_path YsV(Seq YsG Yhrk)s(YekI false)caller ->YdW start s bs arr ->Yj5h s bo arr pl rows n bs) ->Yivm start caller bo arr pl rows n bs.
Proof.
intros M Order Each s Path Live.
exact(Yj5j s bo arr pl rows n bs(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))Order(Each s Path Live)).
Qed.
End Qv1.
Module QJM.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB.
Import QTl QvE.
Import QAV Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8.
 
Import Qv1 Qzs QaH QXz.
 
Definition YWc(s:state 64 HostMemory.HostMemory)(bo raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N):=exists hp,Yo s hp/\Yan s bo 40 raw/\Yan s bo 72 stable/\
YHW s raw rdata rn rcap hp/\YHW s stable sdata sn scap hp.
Definition Yt9(s:state 64 HostMemory.HostMemory)(bo b:word 64)(len:N):=exists raw rdata rn rcap stable sdata sn scap,YWc s bo raw rdata rn rcap stable sdata sn scap/\YiH raw rdata rcap stable sdata scap b len.
 
Definition Yj5l(V P:word 64->N->Prop)(Inner:table_instance->Prop):=forall b len,P b len \/YI5 Inner b len ->forall c k,V c k ->YV b len c k.
Import QK0 QchM Qls Qmm QFZ QcoT Qb9 Qcj QchY QcoV Q29 QYk Q1x Qkm.
 
Definition Yj5m(sys:state 64 HostMemory.HostMemory)(buf:word 64)registry regions(P:word 64->N->Prop):=YBE P buf 64/\
(forall top which ix,Yo sys top ->FLOOKUP(globals sys)(Yag which)=Some(ValWord(Yx ix)) ->YaB sys top ix ->forall c k,YZ ix c k ->YBE P c k) /\
forall tx,Yo sys tx ->Yih sys(YcS(YcS(Yiqm registry regions)tx)) /\
forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys tx ix ->Yau ix=60/\Yih sys(YcS(YcS(Yir7 ix)tx)).
Lemma Yj5n(sys last prior:state 64 HostMemory.HostMemory)bs arr buf prev hp dir packet registry regions records zones X:YFj sys bs ->Y8A sys bs arr prev last hp dir prior packet registry regions records zones X ->Yix1 last sys hp dir bs arr buf records zones X ->Yj5m sys buf registry regions(YnV last hp dir registry regions X).
Proof.
intros Header Saved Facts.
pose proof Saved as(ws&pl&msg&Group&Accounts&_).
pose proof Facts as(parts&Buf&Cover&_&_&_&_&Back&_&_&Storage).
assert(Avoid:forall c k,X c k ->YBE(YnV last hp dir registry regions X)c k).
{ intros c k I p n J.
destruct(Y8C X prior last hp registry regions packet dir Group Accounts p n J)as(_&_&_&Away).
exact(Away c k I). }
split;[exact(Avoid buf 64 Buf)|split].
- intros top which ix H Name Ready c k Seg.
destruct which.
+destruct(Storage top H Header)as(st&K&_&Good&_&_&In).
assert(ix=st).
{ refine(Ya8 sys top top ix st(YaQ sys top ix Ready)
(YaQ sys top st Good)_);rewrite Name in K;now injection K. }
subst st;exact(Avoid c k(In c k Seg)).
+destruct(Back top ix H Ready Name)as(h0&H0&A&G).
exact(Avoid c k(Cover h0 ix H0 A(or_intror G)c k Seg)).
- intros tx H;split.
{ exact(Yj2g last sys prior bs arr prev hp dir packet registry regions records zones X buf tx Saved Facts H). }
intros ix Name Ready.
destruct Facts as(ps&_&_&Pair&Free&D&Carry&Origin&Back2&Cat&_).
split.
+destruct(Storage tx H Header)as(st&K&Size&Good&_).
assert(ix=st).
{ refine(Ya8 sys tx tx ix st(YaQ sys tx ix Ready)
(YaQ sys tx st Good)_);rewrite Name in K;now injection K. }
subst st;exact Size.
+exact(proj2(Yj2i last sys prior bs arr prev hp dir packet registry regions records zones X ps tx ix buf
Saved D Pair Free Cat Carry Origin Back2 H Name Ready)).
Qed.
 
Definition Yj5o(sys:state 64 HostMemory.HostMemory)bo bs arr buf v prev Inner hp registry regions private:=Yix8 sys bs arr buf v prev Inner hp registry regions private/\
Yj5l(Yt9 sys bo)private Inner/\Yj5m sys buf registry regions private.
Definition YQc(sys:state 64 HostMemory.HostMemory)bo bs arr:=forall buf,FLOOKUP(globals sys)YbC=Some(ValWord buf) ->exists v prev Inner hp registry regions private,Yj5o sys bo bs arr buf v prev Inner hp registry regions private.
 
Theorem Yj5p(start sys:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->YQc sys bo bs arr ->count_state start sys bo arr pl rows n bs cell ->exists buf v prev inner hp registry regions private,Yj5o sys bo bs arr buf v prev inner hp registry regions private/\
YiK bs buf prev/\
Yih sys(YcS(YhZ sys)) /\
(forall tx,(forall h,Yo sys h ->w2n h<=w2n tx) ->forall packet,YmP bs arr tx packet prev).
Proof.
intros M B Root Sel(((Cat&Entry&Linked&Reads&Order) &Arch&Addr) &Count).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ change Yai with(Seq Qc2.fresh_tx_call(Ydg false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start sys Qc2.fresh_tx_call M B eq_refl Fresh)as(top&Pt&_&Hi&Al).
destruct Cat as((_&Low&Before&_) &_& (h&log&buf&items&index&_&_&K&_) &_).
destruct(Sel buf K)as(v&prev&inner&hp&registry&regions&private& (Saved&Clear)).
pose proof Saved as(_&_&_&Live&_).
exists buf,v,prev,inner,hp,registry,regions,private.
refine(conj(conj Saved Clear)(conj(Order buf K v prev Live)(conj Reads _))).
intros tx Limit packet c k Seg.
destruct Entry as(h0&world&item&H& (Base&_) &Witness&_&Layout).
destruct Live as(h1&H1&_&_&_&Witness1).
pose proof(YiPy sys h0 h1 world v item prev Witness Witness1)as E;subst item.
destruct(Layout c k Seg)as[Old|[New _]];[now left|right;left].
split;[exact New|].
refine(N.le_trans _ _ _ _(Limit h0 H)).
exact(proj2(proj2(Yk3 sys h0 world prev(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Base)Witness c k(or_intror Seg)))).
Qed.
End QJM.
Module QNU.
Import Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Local Example output_unique_check:forallb(YaG Yh2 YYg)(functions guestAst)=true/\
YeY(fun p=>negb(separated Yh2 YYg p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij Qag Qaf QWz Qaa QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QaR QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD.
Open Scope N_scope.
 
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR.
Local Definition merge_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Local Example fresh_no_merge:forallb(YaG merge_mark Qyb.fresh_member)(functions guestAst)=true/\
excludes_site merge_mark Qyb.fresh_member QayA.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yj5q(start sys en:S)tx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yo sys tx.
Proof.
intros M Base Root Route Ts.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(After:exists mid,evaluate(QayA.fresh_tx_call,sys)=(None,mid) /\
reached(Ydg false)mid Ybm en).
{ destruct(Ya2 _ _ _ _ Route)as[(Bad&_)|(q&mid&Step&More)].
- discriminate Bad.
- destruct(QbE.seq_child_cases QayA.fresh_tx_call(Ydg false)sys mid q Step)as[(-> & ->)|(-> &Run)].
+destruct fresh_no_merge as[Closed Safe].
pose proof(YaU _ _ Closed _ _ _ _ C Safe More)as Bad.
change(true=false)in Bad;discriminate Bad.
+exists mid;exact(conj Run More). }
destruct After as(mid&Run&More).
assert(Left:reached QG.entry_call start QayA.fresh_tx_call sys).
{ change Yai with(Seq QayA.fresh_tx_call(Ydg false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(YePZ start sys mid M Base Left Run)as(base&stop&Heap&Name&_).
destruct edit_room_checks as(Closed&Safe&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Cm.
pose proof(eq_trans(proj2(Yal _ _ Closed _ _ _ _ Cm Safe More))Name)as Same.
rewrite Ts in Same;injection Same as ->;exact Heap.
Qed.
Import QcpL Qac QJM.
Definition Yj5r(sys en b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,Yj5o sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first tailfin initialX,let Q:=YI5 Inner in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n arr+128<=floor/\
Yby b msg/\
Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yb9(YixC sys dir)sys en/\
Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop/\
96<=w2n stop-w2n packet/\
Ys9(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\
Yb9 private sys b/\
Yj5a sys en packet/\
(forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRH sys b p) /\
Yb1 b tx/\named_storage_index_covered b initialX/\
Ydn b bs tx buf arr msg owns initialX/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC(YBE private)initialX hp0 hp packet/\
Yk7 registry oldRegions records zones/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) /\
w2n msg+176<=w2n packet/\
(forall c l,Q c l ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l))) /\
account_snapshot sys b bs tx/\
Yb9 Q sys b/\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Import Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI.
Lemma Yj5s {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra final:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YAx->Prop):
(forall hp parts records zones,extra hp parts records zones ->final hp parts records zones) ->Yl t=Yl s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns final.
Proof.
intros Transfer Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &More) &IX)].
assert(Move:forall h reg rs,Yc1 s h reg rs ->Yc1 t h reg rs).
{ intros h reg rs G;eapply YkI;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YAN _ _ _ _ _ _) /\ _=>split;[|exact(Transfer _ _ _ _ More)]end.
all:try match goal with|- _/\ YAN _ _ _ _ _ _=>split;[exact Packet|eapply Yeb8;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yuc s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
Import QK9.
Lemma Yj5t(sys en b:S)bs pl rows n bo arr:Yl b=Yl en ->Yj5r sys en en bs pl rows n bo arr ->Yj5r sys en b bs pl rows n bo arr.
Proof.
intros Frame Work buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&tailfin&initialX&ArrFloor&Warm&Owner&DirKeep&SourcePub&Size&Iterator&PrivateKeep&Motion&Header&Name&Index&Workspace&Input&FitPacket&Watch&Snap&Keep&WSName&LogName).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,tailfin,initialX.
cbn zeta.
do 19(split;[shelve|]). Unshelve.
all:try assumption.
all:try exact(YdX sys en b bs tx Frame Snap).
all:try exact(Yzv en b bs tx buf arr msg _ initialX Frame Workspace).
all:try solve[intros c l Seg;exact(YuU en b bs tx msg fence first _ Frame(Watch c l Seg))].
all:try solve[match goal with|- ?Z=>let app:=eval pattern b in Z in lazymatch app with ?P _=>change(P(Yl b));rewrite Frame;assumption end end].
eapply Yj5s;[|exact Frame|exact Input].
intros hp parts records zones(A&B&ix&K&W&Cat).
split;[exact A|split;[exact B|exists ix;split;[|split;[exact W|]]]].
all:match goal with|- ?Z=>let app:=eval pattern b in Z in lazymatch app with ?P _=>change(P(Yl b));rewrite Frame;assumption end end.
Qed.
Theorem Yj5u(start sys out en b:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->count_state start sys bo arr pl rows n bs cell ->YlL start bo pl bs cell ->reached QG.entry_call start Yas out ->reached Yai sys Ybm en ->YQc sys bo bs arr ->Yj5r sys en b bs pl rows n bo arr ->Yj01 sys out en b bs pl rows n bo arr.
Proof.
intros M Base Root State(root&Rb&Pl&_&_&_&_&_&_&Bound)Init MergePath Sel Work.
assert(PLName:Ya out(strlit "pl")pl).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeG _ _ _ _ start root Route(proj1 M)Rb)as(o&Visit&Path).
pose proof(YM0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as KeepPl.
destruct output_unique_check as[Closed Static].
pose proof(YdbB _ _ Closed QG.entry_call start Yas out o(proj1 M)Static eq_refl Init Visit)as Same.
rewrite Same. unfold Ya in*;rewrite<-KeepPl;exact Pl. }
destruct(Yj5p start sys bo arr pl rows n bs cell M Base Root Sel State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private&Chosen&Order&Reads&Old).
pose proof(proj1 Chosen)as Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Chosen)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&tailfin&initialX&ArrFloor&Warm&Owner&DirKeep&SourcePub&Size&Iterator&PrivateKeep&
(boundary&Top&Steps) &Header&Name&Index&Workspace&Input&FitPacket&Watch&Snap&Keep).
pose proof(Steps v prev(proj1(proj2(proj2(proj2 Archive)))))as Move.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ destruct Owner as(_&_&_&_&_&hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yj5q start sys en tx M Base Root MergePath Ts)as Ptr.
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
pose proof Input as((h1&os&fs&ws1&Pt&_&_&BsEnd&TxEnd&StartMsg&_) &_).
pose proof State as(((((_&Low&PL&_) & (idx&hh&key&j&bs0&tab&_&_&_&_&_&_&_&BA&_) &
(hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_) &_) &_) &_).
pose proof(Limit hcat Hcat).
exists tx,log,buf,name,dir,floor,packet,stop,msg,fence,first,tailfin,prev,v,initialX,hp0,registry,oldRegions,private,Inner.
split;[exact ArrFloor|split;[exact Warm|split;[exact Owner|split]]].
{ intros w q Live.
exact(YiPz bs arr tx packet boundary prev q ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Top(Move w q Live) (Old tx Limit packet)). }
do 8(split;[assumption|]). split.
{ intros w0 i w q L Live.
destruct(QfM.live_cache_unique sys v prev w0 i(proj1(proj2(proj2(proj2 Archive))))L)as(_& ->).
intros p k Lo Wide Upper;exact(Move w q Live p k Lo Wide ltac:(lia)). }
do 10(split;[assumption|]);exact Keep.
Qed.
End QNU.
Module QcpM.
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
Import Qb2 QA6 QeE QT Qag QeS QbP Qff Qex Qai Qaf QJ Qac Qqt QN QG QTK Qlg.
Open Scope N_scope.
Import Qxt QoO Qam QOt Qhp QaX QaN Qdg QbW QQ Qfx Qau Qad Qae QZ Qaj Qa4 Qah Qab Qaa Qav Qdh Qib Qbz QaM.
Import Qr7 Qaw9 QaA QbF Qar Qcq QfJ Qd7 QaR Qbv Qa7 Q21 Qbf Qaf QJ Qm0 QY Qck QbN Qca Qys QU QaS Qaz QaD.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition Yj5v:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"].
Local Definition inside_tx f:=Yhr f&&Ydm f.
Local Example count_keys_ok:forallb(fun k=>forallb(Qag.entry_ok k inside_tx)(functions guestAst) &&keeps_key k inside_tx Yai&&keeps_key k inside_tx Ybm)Yj5v=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj5w(sys en mark:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
code sys=Yh ->reached Yai sys Ybm en ->evaluate(Ybm,en)=(None,mark) ->YbR sys bo arr pl rows n bs cell ->FLOOKUP(globals sys)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall a,YgR pl bo a ->memory en a=memory sys a) ->
(forall a,YgR pl bo a ->memory mark a=memory en a) ->YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)mark ->YbR mark bo arr pl rows n bs cell.
Proof.
intros owns C At Run(Payload& (idx&Journal) & (front&j&k&items&r&_&_&K&Al&_) &top&d&ps&rs&zs&kb&low&_&_&_&_&_&Limit&_)Key Log Buf Order Floor Base End Earlier After(Tables&Cat).
change(FLOOKUP(globals sys)YbC=Some(ValWord k))in K;rewrite Buf in K;injection K as<-.
pose proof(YP _ _ C _ _ At)as Ce.
assert(Globals:forall key,List.In key Yj5v ->FLOOKUP(globals mark)key=FLOOKUP(globals sys)key).
{ intros key I;pose proof count_keys_ok as OK;apply forallb_forall with(x:=key)in OK;[|exact I].
apply andb_true_iff in OK as(Pair&Call);apply andb_true_iff in Pair as(Closed&Body).
rewrite(Yar _ _ Closed(Ybm,en)Ce Call _ _ Run).
exact(proj2(Yal _ _ Closed _ _ _ _ C Body At)). }
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_&_&_&_&_&B&_).
destruct Cat as(h&parts&records&zones&old&fresh&ix&Ptr&Dir&D1&D2&G&R&Apart&Ix&Width&High&Ready&Gap&BufGap&Sep&AF&Bound&Regions&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Payload)as Bs.
assert(Keep:forall a,YgR pl bo a ->memory mark a=memory sys a)by(intros a I;exact(eq_trans(After a I)(Earlier a I))).
refine(YeHx sys mark bs pl rows n bo arr tx log buf cell dir floor idx idx(w2n hp)msg fence first
_ Journal Key Bs Log _ _ _(Yqh mark bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)_).
- constructor;try assumption;split;lia.
- intros key I;apply Globals;unfold Yj5v;cbn[List.In]in*;tauto.
- destruct Journal as(h0&key&j0&owner&tab&_&_&_&_&_&_&_&_& (Bo&Fit&_&Fields) &_).
split;[rewrite Globals by(unfold Yj5v;cbn[List.In];tauto);exact Bo|split;[exact Fit|split;[exists hp;split;[exact H|lia]|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
intros off v I;destruct(Fields off v I)as(Sz&Dom0&Read).
split;[exact Sz|split;[rewrite Dom,(YbD _ _ _ _ At);exact Dom0|]].
unfold Yj;rewrite Keep;[exact Read|].
unfold YgR;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
- destruct Payload as(_&P&PE&L&RE&Row&Count).
split;[exact B|];repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgR;cbn[List.In];tauto);assumption.
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(YeFY mark hp dir parts records zones(w2n hp)Dir(N.le_refl _)).
Qed.
End QcpM.
Module Q34.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB.
Import QTl QvE.
Import QAV Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8.
Import QgT QfJ QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq.
Import QRt QcpM Qbv.
 
Theorem Yj5x input ctxt s0 k lower bo arr pl rows n bs cell(sys en mark:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YlL start bo pl bs cell ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->evaluate(Ybm,en)=(None,mark) ->lower<=clock mark ->count_state start sys bo arr pl rows n bs cell ->Ybc start pl ->w2n(YE bs)+52<=w2n bo ->YdW start en bs arr ->Yj02 start sys en bs pl rows n bo arr ->YcG en bs ->(forall a,YgR pl bo a ->memory en a=memory sys a) ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals sys)sk_key=Some(ValWord(YE bs)) ->Y2I start sys en pl bs ->count_state start mark bo arr pl rows n bs cell.
Proof.
intros D start U P(b&_&_&_&_&_&_&Sponge&Key&Bound)R Visit Inc Time(((Cat&_&_&_&_) &_&Addr) &Count)Nib BO Before Sites Linked Earlier CellName Sk Passed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_&top&directory&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top).
destruct(Yj03 input ctxt s0 k sys en mark bs pl rows n bo arr lower D M(Yae _ _ _ D)U P R Visit Inc Time Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)Sites)as(Steps&Finish).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R Visit))as Code.
pose proof(Yiva start en mark bs arr Code Inc ltac:(lia)ltac:(lia)ltac:(lia)Steps Before)as Cache.
specialize(Finish Before).
destruct Finish as((NewArchive& (dir&Reads&Zones) &Order) &_& (Out&_) &Keep&Late&LowKeep&tx&j&buf1&cell1&dir1&floor1&packet&stop&msg&fence&first&Floor&Base&End&_&_&Cell1&Log&Buf&Catalog).
rewrite CellName in Cell1;injection Cell1 as<-.
pose proof(Yj5w sys en mark bs pl rows n bo arr tx j buf1 cell dir1 floor1 msg fence first packet stop(YP _ _(proj1 M)_ _ R)Visit Inc Cat Sk Log Buf Key Floor Base End Earlier Late Catalog)as Post.
assert(Archive:Yj46 mark bs arr)by(intros hp0 H0 Al;exact NewArchive).
pose proof(Keep Linked)as Link.
assert(Same:Yj mark bo 64=Yj sys bo 64)by(unfold Yj;rewrite Out by lia;apply Earlier;unfold YgR;cbn[List.In];tauto).
refine(conj(conj(conj Post(conj Cache(conj Link(conj(YhdK mark dir Reads Zones)Order)))) (conj Archive _))(eq_trans Same Count)).
intros b1 name p Root In Bind Spot PlRoom Room.
rewrite(LowKeep p Spot ltac:(lia)).
exact(eq_trans(Passed b1 name p Root In Bind Spot PlRoom Room)(Addr b1 name p Root In Bind Spot PlRoom Room)).
Qed.
End Q34.
Module QcpN.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QLG Q0n QSt QCm Qkj Qdq QdJ Qaa.
Local Opaque guestAst Yh Ybf Yeu.
Import QcGw Qb1L QLG QED Qqt Qah7 QL6 QAL QAt Qsv Qgo QZ Qbu Qc4.
Local Opaque guestAst Yh Ybf Yeu.
 
Import QaP QcGx QcGy QQS QpT Q3N Qd7 Qan Qfl Qdx.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yj5y(start first site ret:S)out bo arr rcs frame:let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
mapped start ->mapped caller ->reached QG.entry_call start YcP site ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->YnC start first bo arr ->Yj first bo 32=Word rcs ->field_word bo rcs caller ->w2n arr<=w2n out ->w2n out+96<=dimword 64 ->YjJ(Yky(w2n out+96))caller ->YdWB caller out ->w2n YG<=w2n bo ->
(forall p args,YN p(strlit "create_ether")args ->YcF Yb4 caller(field_word bo rcs)p(strlit "create_ether")args) ->
(forall a,cells frame a ->w2n a+8<=w2n bo+88) ->YhrR caller frame.
Proof.
intros caller M Mc Site Bo(pub&count&txs&ptr&Pub&Count& (_&_&_&Fields) &Gap&Above&Room)Cell Init Order Fit Floor Sponge Front Create Cells high u dst At D a Own.
destruct(Fields 32 ptr ltac:(cbn;tauto))as(_&_&E);unfold Yj in E,Cell;rewrite Cell in E;injection E as<-.
pose proof(proj1 Mc)as Cc.
destruct(Yh9e high start site ret u out M Cc Site At)as(pub2&n2&j&Pub2&N2&Id&_&Lt).
pose proof(YejP start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold Ya in N2,Count;rewrite Count in N2;injection N2 as<-.
assert(IdC:Ya caller(strlit "index")(n2w j))by(unfold Ya;rewrite<-(YejO high caller u Cc At);exact Id).
pose proof(YhrQ caller bo rcs out j(w2n count)Cc Bo IdC Lt ltac:(lia)ltac:(lia))as Dest.
pose proof(YdXK caller bo rcs out Mc Bo ltac:(lia)Fit Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(YhrO high u j dst Id D)as(b&p&Bu&Read&Addr).
rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ Cc receipt_keeps_block_name At)),Bo in Bu.
injection Bu as<-;unfold Yj in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as<-.
subst dst;pose proof(Cells a Own);intro Eq;apply(f_equal w2n)in Eq;destruct high;rewrite Yq in Eq by lia;lia.
Qed.
End QcpN.
Module QcpO.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg Q2S QEv Qcq Qd7 Q3j.
Import HostMemory.
Open Scope N_scope.
 
Lemma Yj5z {F}(s:state 64 F)hp bs pl rows n bo arr c read:Yo s hp ->w2n hp<=w2n Yz ->YhrW s hp bs pl rows n bo arr c read ->read(bo+n2w 56)%w.
Proof.
intros Ptr Fit(_&_&Restore).
apply NNPP;intro Miss.
set(t:=set_memory(combin.UPDATE(bo+n2w 56)%w(panSem.Word(n2w 0)) (memory s))s).
assert(Keep:forall a,read a ->memory t a=memory s a).
{ intros a A;unfold t;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _);congruence. }
destruct(Restore t hp Ptr ltac:(lia)eq_refl eq_refl Keep ltac:(intros;reflexivity))as(_& (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&Gap& (_&_&_&Fields) &_) &_).
destruct(Fields 56 arr ltac:(cbn;auto))as(_&_&Value).
unfold Yj,t in Value;cbn[memory set_memory]in Value;rewrite combin.APPLY_UPDATE_THM in Value.
destruct(decide _)in Value;[|congruence].
injection Value as<-;change(w2n(n2w 0:word 64))with 0 in Gap;lia.
Qed.
Theorem Yj60 {F}(caller:state 64 F)bo arr pl rows n bs frame:mapped caller ->
(forall s,caller_path YsV(Seq YsG Yhrk)s(YekI false)caller ->exists c raw stable read,Yhrc s bo arr pl rows n bs c raw stable read/\forall a,cells frame a ->read a) ->YdVi caller frame.
Proof.
intros M Seed flag tail u ptr Path Operand.
set(q:=DecCall(YIh flag)One(strlit "lst_push")(Y0h flag)tail)in*.
destruct stable_loop_routes as(Owner&Replace&Marked&_&Safe&_).
assert(Origin:forall mark,forallb(YaG mark outside_transaction)(functions guestAst)=true ->enclosing_on_spine YsV mark outside_transaction Yb4=Some(Seq YsG YAm) ->mark q=true ->exists s c raw stable read,mapped s/\Yhrc s bo arr pl rows n bs c raw stable read/\
(forall a,cells frame a ->read a) /\reached(Seq YsG YAm)s q u).
{ intros mark Closed Which Hit;destruct(Y3a YsV mark outside_transaction Closed _ _ Which caller u _(proj1 M)Path Hit)as(s&Prefix&Within).
destruct(Seed s(Yhrm YsV(Seq YsG Yhrk)_ _ _ _ Prefix eq_refl _ Replace))as(c&raw&stable&read&Pair&Covers).
exists s,c,raw,stable,read;exact(conj(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Prefix))(conj Pair(conj Covers Within))). }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Path).
enough(Live:exists read,YB4 u ptr read/\forall a,cells frame a ->read a).
{ destruct Live as(read&Vec&Covers);intros z rv Run;destruct(Yhrt u ptr read Mu Vec z rv Run)as(slot&V&K).
exists slot;split;[exact V|intros a W;exact(K a(Covers a W))]. }
destruct flag.
- pose proof(proj1 ProofBatch0082.QX9.exclude_stable_push)as Closed.
destruct(Origin YqB Closed Owner eq_refl)as(s&c&raw&stable&read&Ms&Pair&Covers&Within).
destruct(Ya2 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Safe Next)as Off;discriminate Off.
+match goal with Run:evaluate(YsG,_)=(None,_)|-_=>pose proof(Yhre _ _ _ _ _ _ _ _ _ _ _ _ Ms Pair Run)as After;pose proof(YQ _ _ _ _ Run Ms)as Mv end.
destruct(Y3a YqB YqB outside_transaction Closed _ _ Marked
_ _ _(proj1 Mv)Next eq_refl)as(entry&Keep&Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(Yhro _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
exists read;split;[exact(Yhrs _ _ _ _ _ _ _ _ _ _ _ _ _ Mv After Keep Operand)|exact Covers].
- destruct raw_loop_receipt_path as(RawOwner&No);pose proof(proj1 raw_push_closed)as Closed.
destruct(Origin YP3 Closed RawOwner eq_refl)as(s&c&raw&stable&read&Ms&Pair&Covers&Within).
destruct(Ya2 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+destruct(Yhri _ u _ bo arr pl rows n bs c raw read Ms(proj1 Pair)Next eq_refl)as(Bo& (Dom&Ptr) &_&Vec&_).
pose proof(YLf u _ _ _(YdC u _ _ _ Bo)Dom Ptr)as E.
change(eval u(Ya9(strlit "bo")(YQ8 false))=Some(ValWord raw))in E;rewrite E in Operand;injection Operand as<-.
exists read;auto.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)No Next)as Off;discriminate Off.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yj61(bs bo a:word 64):=w2n a+8<=w2n bs \/a=(bo+n2w 56)%w \/a=(bo+n2w 64)%w.
Theorem Yj62(start caller:S)bo arr pl rows n bs frame:mapped caller ->Yivj start caller bo arr pl rows n bs ->
(forall a,cells frame a ->Yj61 bs bo a) ->YdVi caller frame.
Proof.
intros M Layout Cells.
apply(Yj60 caller bo arr pl rows n bs frame M).
intros s Path;destruct(Layout s Path)as(c&raw&stable&read&hp&Pair&H&Live&Cover).
exists c,raw,stable,read;split;[exact Pair|].
pose proof Pair as((_&_&_& (h&data&count&cap&A&_&_&_&_& (_&Limit) &_) &base&P&Cat) &_).
unfold Yo in A,P;rewrite H in A,P;injection A as<-;injection P as<-.
intros a Own;destruct(Cells a Own)as[Low|[->| ->]].
- apply Cover;right;now left.
- exact(Yj5z s hp bs pl rows n bo arr c read H Limit Cat).
- exact(proj1(proj2 Cat)).
Qed.
End QcpO.
Module QcpP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaP QJ Qaf QN QL6 QcGv Qb1q QW4 Qaw QZ Qag Qgo Qkj QA0 Qbu Qdx Qfl Qao Qak Qab Qc4 QcV Qc1 Qac QcGz QED Qagi QQS Qan QcGy QSt Qagf.
Open Scope N_scope.
Local Opaque evaluate.
Import HostMemory.
Import QcpO QEv QcH5 QcH0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yj63(start s t:S)bo out arr pl rows n bs frame:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n out ->YjJ(Yky(w2n out+96))s ->YdWB s out ->Yivj start s bo arr pl rows n bs ->
(forall a,cells frame a ->w2n YG<=w2n a/\Yj61 bs bo a) ->YhrV s frame ->evaluate(Yb4,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bo Order Space Floor Sponge Loop Cells(Field&Calls0)Run.
pose proof(w2n_lt out)as Fit.
assert(Window:YdXL frame(w2n YG)(w2n out)).
{ intros a A;destruct(Cells a A)as(L& [E|[E|E]]);split;try assumption;try lia;rewrite E,Yq by lia;lia. }
pose proof(YhrU s out frame M Floor Sponge Window Field(Yj62 start s bo arr pl rows n bs frame M Loop(fun a A=>proj2(Cells a A)))Calls0)as Sites.
destruct(YhrN s out frame M Floor(fun a Own=>proj2(Window a Own))Sites)as(Rest&Calls).
apply(YdKz s t frame(proj1 M));[|exact Calls|exact Run].
intros p In Store;destruct(YdLU p)eqn:Counter;[|exact(Rest p In Store Counter)].
assert(Member:List.In p(filter YdLU(invariant_sites YKs Yb4)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([n0 name] & <- &Site).
assert(Small:n0<=48).
{ cbn[YdLT List.In]in Site;destruct Site as[E|[E|[E|[E|[]]]]];injection E as<- <-;lia. }
intros u r v At Live Write Flow;apply(holds_local frame(memory u));[|exact Live].
intros a Own;pose proof(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M)
(eq_refl:keeps_key(strlit "bo")Yny Yb4=true)At))as Name.
destruct(proj2(Cells a Own))as[Low|[->| ->]].
- assert(Before:w2n a<w2n(bo+n2w n0)%w)by(rewrite Yq by lia;lia).
exact(proj2(proj2(Yelc u v _ _(bo+n2w n0)%w a r(path_mapped _ _ _ _ M At)(YdC u _ bo n0(eq_trans Name Bo))Before Write))).
- exact(Yhrr u v bo 56 n0 name r(eq_trans Name Bo)ltac:(lia)ltac:(lia)ltac:(lia)Write).
- exact(Yhrr u v bo 64 n0 name r(eq_trans Name Bo)ltac:(lia)ltac:(lia)ltac:(lia)Write).
Qed.
End QcpP.
Module QZS.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QLG Q0n QSt QCm Qkj Qdq QdJ Qaa.
Local Opaque guestAst Yh Ybf Yeu.
Import QcGw Qb1L QLG QED Qqt Qah7 QL6 QAL QAt Qsv Qgo QZ Qbu Qc4.
Local Opaque guestAst Yh Ybf Yeu.
 
Import QaP QcGx QcGy QQS QpT Q3N Qd7 Qan Qfl Qdx.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpN QcpP QcpO QEv QcGt Qcb QLh QcH0 Qac Qam Qagf QA0 QQS Qkj QQ QG Qbr QaU QuA Qcp3.
 
Definition Yj64(start caller:S) (bs bo:word 64):=forall p f args,(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->forall u b ls rt r v,reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,v) ->Yaf r ->forall a,YdN start a ->
(Yj61 bs bo a \/a=(bo+n2w 32)%w) ->memory v a=memory u a.
Theorem Yj65(start first site ret cut merge:S)ls out lower bo arr pl rows n bs rcs:let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower<=clock ret ->reached QG.entry_call start Yeu caller ->evaluate(Yb4,caller)=(None,cut) ->Yl cut=Yl merge ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->YdN start bo ->w2n bs+80<=w2n bo ->w2n arr<=w2n out ->YnC start first bo arr ->Yj first bo 32=Word rcs ->field_word bo rcs caller ->Yivj start caller bo arr pl rows n bs ->Yj64 start caller bs bo ->forall a,YdN start a ->Yj61 bs bo a ->memory merge a=memory caller a.
Proof.
intros caller M Base U P Visit Call Run Time Cont Exec Frame Bo Spot Order FitArr Seed Cell Init Loop Accounts a LowSpot Watch.
pose proof(proj1 LowSpot)as Low;pose proof(proj1 Spot)as Front.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
assert(Entry:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Visit|eapply bound_run;exact Call]).
pose proof(YdWC start _ ret out M Base Entry Run)as Sp.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YhrK start caller lower bo M Base U1 P1 Cont Time Bo)as(ptr&Out&Space&Fit&Floor).
assert(Nm:Ya caller(strlit "out")out)by apply hw_new.
assert(ptr=out)by(unfold Ya in Out,Nm;rewrite Nm in Out;now injection Out).
subst ptr.
assert(Top:w2n a+8<=w2n bo+88).
{ destruct Watch as[L|[->| ->]];[lia|rewrite Yq by lia;lia|rewrite Yq by lia;lia]. }
change(memory(Yl merge)a=memory caller a);rewrite<-Frame.
refine(Yj63 start caller cut bo out arr pl rows n bs(YiE a(memory caller a))Mc Bo Order Space Floor Sp Loop
ltac:(intros x ->;auto)_ Exec eq_refl).
split.
- refine(Yj5y start first site ret out bo arr rcs _ M Mc Visit Bo Seed Cell Init FitArr Fit Floor Sp Front _ _).
+intros p args Here u b ls0 rt r v At Live Enter E Done.
unfold field_word in*.
rewrite(Accounts p _ args(or_introl eq_refl)Here u b ls0 rt r v At Enter E Done(bo+n2w 32)%w(low_spot_up start bo(bo+n2w 32)%w Spot ltac:(rewrite Yq by lia;lia))(or_intror eq_refl));exact Live.
+intros x ->;exact Top.
- intros p f args _ Kind Here u b ls0 rt r v At Live Enter E Done.
exact(eq_trans(Accounts p f args Kind Here u b ls0 rt r v At Enter E Done a LowSpot(or_introl Watch))Live).
Qed.
End QZS.
Module QcpQ.
Import Qao.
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
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import HostMemory.
Import QagR Q3b QeT QtJ QagP Qon QdQ Qcq Qca QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qchp QcmE Qb1k Qkj Qbu Qbn QA0.
Import QagS QZS QcpO QaV QuA Qan QaR QaA QaI Qar QbP Qaz QaD Qaq QZ.
Import Parameters.
 
Definition Yj66(start x y:S)bs pl rows n bo arr:=exists tx log buf msg fence first,Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
w2n log+YJ<=w2n bo/\w2n(YE bs)+64<=w2n bo/\
forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\
forall b len p,X b len ->YB b len p ->
((w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b) \/
(w2n p+8<=w2n bs/\YdN start p)) ->memory y p=memory x p.
Lemma Yj67(start x y:S)bs pl rows n bo arr a:Yj66 start x y bs pl rows n bo arr ->YdN start a ->(Yj61 bs bo a \/a=(bo+n2w 32)%w) ->memory y a=memory x a/\exists hp,Yo y hp/\w2n a+8<=w2n hp<=w2n Yz.
Proof.
intros(tx&log&buf&msg&fence&first&Tables&Log&Key&Step)Low Kind.
set(X:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Step X Tables)as((top&os&fs&warm&H&_&Max&_&_&_&_&_&_&_&_&_&_&_&_&Span) &Keep).
assert(Bo:X bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof(Span bo 72 Bo)as(_&_&End).
pose proof(w2n_lt top).
destruct Kind as[[Small|Off]|Off].
- assert(R:X(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;auto).
pose proof(Span _ _ R)as(_&_&Limit).
change(w2n(n2w 88:word 64))with 88 in Limit.
pose proof(proj1 Low)as Front;change(w2n YG)with 2701132496 in Front.
split;[apply(Keep _ _ a R);[unfold YB;change(w2n(n2w 88:word 64))with 88;lia|right;auto]|exists top;split;[exact H|lia]].
- assert(A:YB bo 72 a)by(unfold YB;destruct Off as[->| ->];rewrite Yq by lia;lia).
split;[apply(Keep _ _ a Bo A);left;auto|exists top;split;[exact H|unfold YB in A;lia]].
- subst a;assert(A:YB bo 72(bo+n2w 32)%w)by(unfold YB;rewrite Yq by lia;lia).
split;[apply(Keep _ _ _ Bo A);left;auto|exists top;split;[exact H|unfold YB in A;lia]].
Qed.
Definition Yj68(start s:S)lower bs pl rows n bo arr:=forall body,List.In body[Yi guestFn_destroy_storage;lookup_body;commit_body] ->forall x y rv,reached Yb4 s body x ->evaluate(body,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->Yj66 start x y bs pl rows n bo arr.
Theorem Yj69(start s cut:S)lower bs pl rows n bo arr:mapped s ->evaluate(Yb4,s)=(None,cut) ->lower<=clock cut ->Yj68 start s lower bs pl rows n bo arr ->Yj64 start s bs bo.
Proof.
intros M Exec Time Steps p f args Name Here u body ls rt r t At Enter Run Flow a Low Kind.
pose proof(YP _ _(proj1 M)_ _ At)as Cu.
destruct(YekK u t f args body ls rt r Cu ltac:(unfold YekJ;tauto)Enter Run Flow)as[rv ->].
assert(Child:reached Yb4 s body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
set(frame:=YiE a(memory u a)).
set(L:=fun z:S=>holds frame(memory z)).
assert(Leaf:forall cmd,List.In cmd[Yi guestFn_destroy_storage;lookup_body;commit_body] ->YdVv Yb4 s cmd L(YdVw frame)).
{ intros cmd In x y val Reach E Live.
pose proof(YaO _ _ _ _ Reach)as T;rewrite Exec,E in T;cbn[snd]in T.
destruct(Yj67 start x y bs pl rows n bo arr a(Steps cmd In x y val Reach E ltac:(lia))Low Kind)as(Eq&hp&H&Bound).
split;[exact(eq_trans Eq Live)|exists hp;split;[exact H|split;[intros b ->;exact(proj1 Bound)|exact(proj2 Bound)]]]. }
assert(Destroy:YdVv Yb4 s(Yi guestFn_destroy_storage)L L).
{ intros x y v A B C;exact(proj1(Leaf _(or_introl eq_refl)x y v A B C)). }
pose proof(Leaf lookup_body(or_intror(or_introl eq_refl)))as Lookup.
assert(Commit:YdVv Yb4 s commit_body(YdVw frame)L).
{ intros x y v A B(C&_);exact(proj1(Leaf _(or_intror(or_intror(or_introl eq_refl)))x y v A B C)). }
destruct Enter as(vs&_&Look&_).
destruct Name as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_create_ether,One)))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(YdVy Yb4 s frame M Lookup Commit _ _ _ Child Run eq_refl).
- assert(Fn:FLOOKUP Yh(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(Yi guestFn_clear_account_preserving_balance,One)))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(YdW4 Yb4 s frame M Destroy Lookup Commit _ _ _ Child Run eq_refl).
Qed.
End QcpQ.
Module QNX.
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
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE.
Import Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB.
Import QTl QvE.
Import QAV Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8.
Import QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq.
Import QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ.
Local Example count_beacon:YkM=YaV.
Proof. vm_compute;reflexivity. Qed.
Import QBT QB0 QuA.
Theorem YDr input ctxt s0 k lower(en:S)bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YlL start bo pl bs cell ->reached QG.entry_call start Yai en ->lower<=clock en ->count_state start en bo arr pl rows n bs cell ->
(YdN start pl/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell)) /\
w2n(YE bs)+52<=w2n bo/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start U P(b&Rb&Pl&Ws&_)At Time State.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
split.
- destruct(YIm start en M At)as(init&_&_&_&_&_&Init&Through&_).
destruct(YLt start init M Init)as(first&First&Path).
pose proof(YaE _ _ _ _ Through).
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Path)).
pose proof(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Path)Through)as ToEn.
pose proof(proj2(Yal _ _(proj1 Qij.ws_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ First) (eq_refl:keeps_key(strlit "ws")Ydm YkM=true)ToEn))as Same.
rewrite count_beacon in First.
pose proof(YfH start first b(proj1 M)First Rb)as ->.
destruct(Yqa input ctxt s0 k b lower D U P ltac:(lia)Rb)as(p&hdr&out&count&_&Nib&_&LocalPl&_).
destruct(Yf25 input ctxt s0 k b lower pl D U P Rb ltac:(lia)Pl)as(Sp&Key).
pose proof(YCI input ctxt s0 k b lower pl D U P Rb ltac:(lia)Pl)as Digit.
unfold Ya in Pl,LocalPl;rewrite Pl in LocalPl;injection LocalPl as<-;exact(conj(conj Sp(conj Nib(conj Key Digit)))(eq_trans Same Ws)).
- assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call en).
{ change Yai with(Seq Qc2.fresh_tx_call(Ydg false))in At.
eapply reached_child;[exact At|apply seq_left_run]. }
destruct YeYK as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Fresh)as(q&st&Cut&Init&Next).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Cut)as Mem.
rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
destruct(Qb7.initialized_block_key_address input ctxt s0 k st D Init)as(b0&B&K).
pose proof(YP _ _(proj1 M)_ _ Init)as C.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
pose proof(proj2(Yal _ _ Keeps _ _ _ _ C Stable Next))as SK.
destruct Qm2.block_pointer_after_init as(F&G).
pose proof(proj2(Yal _ _ F _ _ _ _ C G Next))as BS.
pose proof State as(((((Bind&_) & (idx&h&key&j&owner&tab&_&Key&_&_&_&After&End&_) &_) &_) &_) &_).
rewrite BS,B in Bind;injection Bind as<-.
rewrite SK,K in Key;injection Key as<-;split;[lia|now rewrite SK].
Qed.
Import Qfm QaR Qn0 QaI Qcj QlS QyY Qij Qr4 Qqt.
 
Lemma Yj6A(start sys out en b:S)bs pl rows n bo arr:mapped start ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->
(exists cell,YbR sys bo arr pl rows n bs cell) ->YdW start sys bs arr ->Yj01 sys out en b bs pl rows n bo arr ->YdW start en bs arr.
Proof.
intros M Root Visit(cell0&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_) (hp0&world&old&_&Work& (Name&_) &_)
(tx&log&buf&cell&dir&floor&packet&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm& (ws&item&_&Place&Live&Tables) &Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Fields&Index&Workspace&Input&PLName&FitPacket&_).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
pose proof(proj2(Yal _ _(proj1 ws_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "ws")Ydm Yai=true)Visit))as W.
pose proof Live as(hp&H&_&_&_&Witness).
pose proof(proj1 Witness)as K;rewrite W,Name in K;injection K as<-.
exists hp,world,item;refine(conj H(conj Work(conj Witness(conj Place _)))).
destruct Tables as(h&os&fs&warm&_&_&_&_&EndTx&StartMsg&_&_&_&_&O&_&_& (Rows&_) &_).
pose proof(Limit hcat Hcat).
intros c k Seg.
destruct(Positions world item Live c k Seg)as[L|[B|B]];[now left|right|right].
all:split;[lia|];intros top xs X Ready.
all:assert(R:forall r,List.In r os ->List.In r((os++fs)++warm))by(intros r I;apply List.in_or_app;left;apply List.in_or_app;now left).
all:pose proof(Yhx en h top bs _ os xs O X(fun r I=>proj1(Rows r(R r I))) (fun r I=>YaQ en top r(Ready r I)))as<-.
all:intros r I p len G;exact(proj2(Rows r(R r I))c k p len(or_intror(or_intror Seg))G).
Qed.
Import QRt QJM.
Definition Yj6B(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YJY start bo arr pl rows n bs cell ->reached QG.entry_call start Yai en ->evaluate(Yai,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path Ym6 YcP site Yai en ->reached Yai en YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yai en Yeu caller ->evaluate(Yeu,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yeu caller Ybm u ->evaluate(Ybm,u)=(None,mark) ->lower<=clock mark ->
(exists cut,evaluate(Yb4,caller)=(None,cut) /\Yl cut=Yl u/\clock cut=clock u) ->YQc en bo bs arr/\Yj5r en u u bs pl rows n bo arr/\
YcG u bs/\(forall a,YgR pl bo a ->memory u a=memory en a) /\
Y2I start en u pl bs.
Theorem Yj6C input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yj6B start lower ->YfQ start lower.
Proof.
intros D start U P Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(Yj5V start lower M _).
intros bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
destruct(Work bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Sites&Link&Count&After).
pose proof(proj1 Origins)as Places.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(YDr input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &CellName) &BO&Sk).
pose proof(Yn _ _ _ _ _ _ Visit Reach)as Route.
assert(Before:YdW start u bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YPN start u(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(out&Init&To).
exact(Yj6A start en out u u bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache(Yj5u start en out u u bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Sel Sites)). }
refine(Yj5x input ctxt s0 k lower bo arr pl rows n bs cell en u mark
D U P Places Root(Yn _ _ _ _ _ _ Visit Reach)Inc Tmark State Nib BO Before _ Link Count CellName Sk After).
intros out Init To world Key Workspaces b final Build Frame Run hp item Ptr WC Seed.
exact(Yj5u start en out u b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Sel(Yj5t en u b bs pl rows n bo arr Frame Sites)).
Qed.
End QNX.
Module QcpR.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import Qac Qae.
Theorem Yj6D {F}(s cut t:state 64 F):code s=Yh ->evaluate(Yb4,s)=(None,cut) ->Yl cut=Yl t ->forall h h',Yo s h ->w2n h<=w2n Yz ->Yo t h' ->w2n h<=w2n h'.
Proof.
intros C Run Frame h h' Hp Max T.
set(low:=w2n h).
assert(Init:YjJ(Yky low)s)by(exists h;exact(conj Hp(conj(N.le_refl _)Max))).
pose proof receipt_heap_track as Check;unfold YC0 in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Marks&Pure) &NoCode).
assert(NoInit:forall q v args,reached Yb4 s q v ->YN q(strlit "mem_init")args ->False).
{ intros q v args Path Here;pose proof(YaU _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoCode Path)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Saved:YbdO Yb4 s low 0).
{ apply(YbdR _ _ _ C Marks);intros lower Earlier k sh tail v Site Bound.
exact(YbdK Yb4 s lower(Yky low)C(Y0d Yb4 s low C NoInit lower Earlier)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct(YbdH Yb4 s 0(Yky low)C(Y0d Yb4 s low C NoInit 0 Saved)
(Yb4,s)ltac:(constructor)Pure None cut Run Logic.I(N.le_0_l _)Init)as(top&H&Bound&_).
assert(Last:Yo cut h').
{ change(Yo(Yl cut)h');rewrite Frame;exact T. }
unfold Yo in Last;rewrite Last in H;injection H as<-;exact Bound.
Qed.
Example count_invocation_checked:forallb(YaG Ym6 QcG.writer_family)(functions guestAst)=true/\
YC0 Yai=true/\Ym6 YcP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yj6E {F}(en site:state 64 F) (arr h:word 64):code en=Yh ->reached Yai en YcP site ->Yo en h ->w2n arr<=w2n h ->w2n h<=w2n Yz ->forall top,Yo site top ->w2n arr<=w2n top.
Proof.
intros C At H Lo Hi top T.
destruct count_invocation_checked as(W&Pure&Mark).
destruct(Yph Ym6 Yai en site YcP(w2n arr)W C Pure(ex_intro _ h(conj H(conj Lo Hi)))At Mark)as(hp&P&Bound&_).
unfold Yo in T;rewrite T in P;injection P as<-;exact Bound.
Qed.
End QcpR.
Module Q8E.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac.
Import ReceiptHistoryRelocationStep QZ4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section Packet.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Yrm:=Yak bs tx/\w2n(YE bs)+64<=w2n arr+128/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\
w2n YG<=w2n bs/\
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n arr+128<=w2n b) /\
(forall b len,Ymu ws item bs pl rows n bo arr tx log builder fence first b len ->O b len).
Definition Yj6F(s:S):=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Definition You(s:S):=Ybv s bs pl rows n bo arr tx log builder msg fence first/\
Y7 s bs tx msg fence first O/\
Yj6F s/\YaC s ws item/\Ycf s ws bs.
Lemma Yj6G(s t:S):YaC s ws item ->Yy t=Yy s ->Ycf s ws bs ->Ycf t ws bs.
Proof.
intros L Data(lo&hi&Min&Forest).
pose proof L as(_&_&_&_&_&_& (_&Slot) &_&Room&_).
exists lo,hi;split;[exact Min|].
refine(Yrr s t ws bs lo hi _ Forest Slot Room _).
intros a _ _;exact(f_equal(fun d=>fst d a)Data).
Qed.
Lemma Yj6H(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->You s ->You t.
Proof.
intros Data Dom Byte(Ix&Own&Names&Live&Place).
split;[exact(Yel s t _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte Ix)|].
split;[exact(YSB s t bs tx msg fence first O Own Data Dom Byte)|].
split;[unfold Yj6F in*;rewrite(f_equal snd Data:globals t=globals s);exact Names|].
split;[exact(Yqc s t ws item Live Data Dom Byte)|exact(Yj6G s t Live Data Place)].
Qed.
Lemma packet_frame(s t:S):Yl t=Yl s ->You s ->You t.
Proof.
intro E;exact(Yj6H s t(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma Yj6I(s:S):You s ->88<=w2n ws/\w2n ws+40<=w2n bs.
Proof. intros(_&_&_&L&P);exact(Yla s ws bs item L P). Qed.
Lemma Yj6J(s:S):Yrm ->You s ->Yfal ws item bs.
Proof.
intros((Lo&_) &Hi&_&_&_&_&Seg&_)P b len Reg;pose proof(Yj6I s P)as(_&Ws).
unfold YV;destruct Reg as[(-> & ->)|I];[lia|destruct(Seg b len I);lia].
Qed.
Theorem Yj6K(s:S):Yrm ->You s ->YbG s ws item(YE bs)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Lay P;pose proof(Yj6J s Lay P)as Key.
destruct Lay as(_&_&_&_&_&_&_&Sub);destruct P as(_&Own&_&Live&_).
refine(YPq s ws item _ bs pl rows n bo arr tx log builder msg fence first Live Key _(YdY s bs tx msg fence first O _ Sub Own)).
intros b len Reg;specialize(Key b len Reg);unfold YV in*;lia.
Qed.
 
Definition YuQ(s:S)(key:word 64):=Qm5.YcL bs key \/YiO s bs tx msg fence first key.
Lemma YSC(s t:S)key:history_relocation_step log s t bs tx msg fence first ->YuQ s key ->YuQ t key.
Proof. intros P[L|R];[now left|right;exact(Yqv s t _ _ _ _ _ _(fun X RX=>proj1(P X RX))R)]. Qed.
End Packet.
End Q8E.
Module QcpS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QbXY QbXV Qhe QbXX QZk QCu Qb6 QKp QXe QY QT QFQ QFt QU QNo QaD QQ QgH QQ2 Qab Qbs QJ QeI Qah Qb9 QiI Qi5 Q0V QaI QTW Qas QnQ QaQ Qae Qea QlH QaW Qcp.
Import ReceiptHistoryRelocationStep Q3a.
Open Scope N_scope.
Import panProps.
Import QmR QbkF.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem Yj6L {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->YiO s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YguF z bs tx msg fence first ca account_row stop row(Yqv s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeZC z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YoX z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YGa s z t tx msg _(YGa z last t tx msg _(YMv last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y5e s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRP s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y5e z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRQ z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
Import Qbe QbYg QbYj Qhe QbhQ Qbed Qbec QbYX QKp QT QCZ QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QN QdC Qaz Qbv QaQ Qea QlH QaW QCI QbLq.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QccI.
Open Scope N_scope.
Import Parameters.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem Yj6M {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->YiO en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yqv en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(Yj6L en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcpS.
Module QM6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qbd Qar QaH Qa9 QeI Qb9 Qwq QtF QnS QaI Qaq Qas QmR QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Local Lemma Yj6N {F}(s:state 64 F)hp owns items base specs fields spec row(bs:word 64):Yc1 s hp owns items ->owns(n2w 88) (w2n bs+80-88) ->88<=w2n bs ->List.Forall2(YaR s base)specs fields ->List.In spec specs ->
(forall r,List.In r fields ->List.In r items) ->Yan s base(record_offset spec)(Yx row) ->YaP s hp row ->w2n bs+80<=w2n(Yx row).
Proof.
intros Group Gap Low Bind Member Sub Slot Linked.
destruct(Ybn s base _ fields spec Bind Member)as(pre&chosen&post&Ord& ((_&Cell) &_)).
assert(InRow:List.In chosen items)by(apply Sub;rewrite Ord;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya8 s hp hp chosen row Ready(proj1 Linked)).
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Head:YZ row(Yx row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1 Ready)as Source.
unfold YV in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Definition Yj6O {F}(s:state 64 F)(key:word 64):=exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
YbZ s bs tx/\
(w2n key+27<=w2n bs+80 \/exists msg fence first,YiO s bs tx msg fence first key).
Theorem Yj6P {F}(s:state 64 F)bo key bs tx:Yikm s bo ->Yj6O s key ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key.
Proof.
intros(base&pl&rows&n&arr&cur&log&buf&msg&fence&first&_&hp&old&fresh&warm&Ptr&Al&_&_&_&_&_&_&B&T&Bg&Tg&_&Group&_&Bounds)
(b&t&B0&T0&Reads&Place)Bb Tt.
rewrite Bb in B;injection B as<-;rewrite Tt in T;injection T as<-.
rewrite Bb in B0;injection B0 as<-;rewrite Tt in T0;injection T0 as<-.
destruct Place as[Low|(m&f&a&Region)].
2:{ exact(YguE s bs tx m f a key Region Reads). }
destruct Reads as((h&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width)).
unfold Yo in Ptr,H,P;rewrite Ptr in H,P;injection H as<-;injection P as<-.
set(owns:=YS bs pl rows n bo arr tx log(Qar.BuilderKeyBuffer buf)fence first).
assert(Gap:owns(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;auto).
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Base.
split.
- exists hp,r;refine(conj Ptr(conj Slot(conj Row(conj Size _)))).
assert(Sep:w2n bs+80<=w2n(Yx r)).
{ refine(Yj6N s hp owns _ tx tx_rows fresh(Build_record_table 8 20 24 32)r bs Group Gap Base Tg(or_introl eq_refl)_ Slot Row).
intros item I;apply in_or_app;left;apply in_or_app;auto. }
pose proof Row as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(Small:w2n key+Yau r+7<=w2n(Yx r))by lia.
exact(proj2(YdCt s(Yx r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl Small))).
- exists hp,q;refine(conj Ptr(conj Cell(conj Tr(conj Width _)))).
assert(Sep:w2n bs+80<=w2n(Yx q)).
{ refine(Yj6N s hp owns _ bs _ old YaF q bs Group Gap Base Bg _ _ Cell Tr).
- apply in_or_app;right;now left.
- intros item I;apply in_or_app;left;apply in_or_app;auto. }
pose proof Tr as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(Small:w2n key+Yau q+7<=w2n(Yx q))by lia.
exact(proj2(YdCt s(Yx q)hp _ _ _ pos _ key _ _ Layout End Al(or_introl Small))).
Qed.
End QM6.
Module QcpT.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QjS QT QU QZ QQ QgH QeI QWp Qoy Qbh QaI QbLd Qb34 QN Qaq Qas QaQ Qae Qea QlH QaW QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
 
Theorem Yj6Q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YIZ hp r key ->YbZ s bs tx ->Yb1 s tx ->
(forall peer,List.In peer tx_rows ->Yf1 s tx peer) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall peer,List.In peer tx_rows ->Yf1 t tx peer) /\
(exists stop target,Yo t stop/\Yj t tx(record_offset spec)=Word(Yx target) /\
YaP t stop target/\YIZ stop target key) /\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros R owns Layout Member OffsetNe Slot Linked Ptr Align Limit Key Indexes Floor Links Map T K V Run.
destruct(Yf2n s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&Query&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split].
{ pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop(proj1 Span)Domain Byte _ _ _).
- apply RecordCell;lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which ReadSlot ReadRow Own b len cell Seg Cell.
pose proof(YfuT s bs pl rows n bo arr tx log builder msg fence first
hp spec r Layout Ptr Member OffsetNe Slot(proj1 Linked)base off row Which ReadSlot ReadRow)as Apart.
destruct(proj1 ReadRow)as(B&W&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len cell Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell). }
split.
{ apply(YhK s t tx Floor);intros peer I.
exact(RecordCell _(transaction_field_fits peer I)). }
split;[|split;[|exact Keep]].
2:{ exists stop,target;split;[exact Stop|split;[rewrite RecordCell,Address by exact(transaction_field_fits spec Member);exact Slot|exact(conj New Query)]]. }
intros peer InPeer.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct(Links peer InPeer)as(cap&other&Heap&Other&Row).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YqF t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yeq s t hp other Row Domain Byte).
assert(Apart:Yaw(YZ other)r).
{ exact(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell).
Qed.
End QcpT.
Module QME.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qar QY QT QFQ QU QZ QaD QTX QQ QQ2 Qab Qbs QJ QeI Qah Qb9 Q3q Q30 Qwq QcpT QWp Qi5 Q0V QaI QTW QN Qaq Qas QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation js:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Definition Yj6R {F}(s:state 64 F)bs tx key:=YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
exists hp r,Yo s hp/\Yj s tx 16=Word(Yx r) /\
YaP s hp r/\YIZ hp r key.
Lemma Yj6S {F}(s t:state 64 F)bs tx key:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yj6R s bs tx key ->Yj6R t bs tx key.
Proof.
intros D M B(Ix&Floor&Links&hp&r&H&Slot&Row&Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
pose proof(f_equal snd D:globals t=globals s)as G.
split;[exact(YEz s t bs tx Ix G M B Mem)|split].
- apply(YhK s t tx Floor);intros;unfold Yj;now rewrite Mem.
- split;[intros spec I;exact(YBi s t tx spec D M B(Links spec I))|].
exists hp,r;split;[unfold Yo;now rewrite G|split;[unfold Yj;now rewrite Mem|]].
exact(conj(YhF s t hp r Mem M B Row)Q).
Qed.
Definition Yj6T {F}(s:state 64 F)bs tx key:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
Yj6R s bs tx key.
Lemma Yj6U {F}(s t:state 64 F)bs tx key:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yj6T s bs tx key ->Yj6T t bs tx key.
Proof.
intros D M B(Bs&Ts&Index);unfold Yj6T.
rewrite(f_equal snd D:globals t=globals s).
exact(conj Bs(conj Ts(Yj6S s t bs tx key D M B Index))).
Qed.
Theorem Yj6V {F}(start s t:state 64 F)bo saved ret key bs tx:mapped start ->reached commit start js s ->Yikz s bo ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "key")key ->Yj6R s bs tx key ->evaluate(js,s)=(Some(panSem.Return ret),t) ->Y5N bo saved s ->Y5N bo saved t/\Yj6T t bs tx key.
Proof.
intros Map Visit(base&pl&rows&n&arr&other&log&buf&msg&fence&first&Tables&Before&After&Gap&Log&Cap&_)Bg Tg K0(Reads&Floor&Links&h0&row&H0&Old&OldRow&Resident)Run(Group&Slot).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
destruct(YyK start s tx(proj1 Map)Visit Tg)as(tab&arg&value&_&Field&Tab&Key&Value).
unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
set(builder:=BuilderKeyBuffer buf)in*.
set(R:=fun z:state 64 F=>Yao z bs pl rows n bo arr tx log builder msg fence first).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YDE commit start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)Log Cap Tab K0 Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&T&K&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:R en/\YbZ en bs tx).
{ apply(Yfui s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Reads Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s en bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Frame addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
account_row tab Tables Member Field)as(h&r&H&_&Addr& (_&Size&_) &Ready&Apart).
subst tab.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Carry:Ybd en stop r).
{ refine(YedT s en hp stop log r Ready _(proj1 Span)Domain Byte Frame).
intros x len b n0[-> ->]Seg;exact(Apart _ _ _ _ Own Seg). }
destruct(RowFrame account_row Member(Links account_row Member))as(next&q&Next&New&Linked).
change(Yj en tx 16=Word(Yx q))in New.
unfold Yo in Stop,Next;rewrite Stop in Next;injection Next as<-.
rewrite Cells in New by lia;rewrite Field in New;injection New as Eq.
assert(Same:r=q)by exact(Ya8 en stop stop r q Carry(proj1 Linked)Eq).
subst q.
assert(Chosen:row=r)by(apply(Ya8 s h0 hp row r(proj1 OldRow)Ready);congruence).
subst row;unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
assert(Order:Yb1 en tx).
{ apply(YhK s en tx Floor);intros spec I;apply Cells.
cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Loc:Yj en tx 16=Word(Yx r))by(rewrite Cells by lia;exact Field).
destruct(Yj6Q en last bs pl rows n bo arr tx log builder msg fence first stop account_row r key value v(proj1 In)Member ltac:(discriminate)Loc Linked Stop Al(proj2 Span)
(Yf2l hp stop r key Resident(proj1 Span)) (proj2 In)Order(fun spec I=>RowFrame spec I(Links spec I)) (path_mapped _ _ _ _ Map At)T K V Eval)as(Final&Read' &Order' &Links' &Key' &Keep).
split.
- refine(Yiku bo saved last t End _).
split.
+exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split;[|exact Final].
apply(Yikl en last(Yi guestFn_htab_set)_ log(proj1(path_mapped _ _ _ _ Map At))eq_refl Eval).
rewrite Names,!FLOOKUP_UPDATE;exact Log.
+pose proof(Yikv s bo hp Group Ptr)as Fit.
unfold Yj;rewrite(Keep bo 72);[|left;left;right;right;right;left;left;right;left;auto|].
*rewrite Frame;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Final as(_&_&_&_&_&_&_&_&_&_&_&_&NewB&NewT&_).
exact(Yj6U last t bs tx key(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(conj NewB(conj NewT(conj Read'(conj Order'(conj Links' Key')))))).
Qed.
End QME.
Module QMM.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QT QU Qb9 Q8P QME Qwq QtF QTW QN Qas QmR QaQ Qae QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation js:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Definition Yj6W {F}(s:state 64 F)bs tx key:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
Ya s(strlit "addr")key/\Yil4 s/\
(w2n key+27<=w2n tx+72 \/exists m f a,YiO s bs tx m f a key).
Theorem Yj6X {F}(s:state 64 F)bo bs tx key:Yikm s bo ->Yj6W s bs tx key ->Yj6R s bs tx key.
Proof.
intros(base&pl&rows&n&arr&other&log&buf&msg&fence&first&J&Tables)
(Bg&Tg&Addr&Fields&Mode).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
destruct(Fields bs tx Bg Tg)as(Ix&Floor&Links).
refine(conj Ix(conj Floor(conj Links _))).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Links account_row Member)as(h&r&H&Slot&Row).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists hp,r;refine(conj Ptr(conj Slot(conj Row _))).
destruct Mode as[Low|(m&f&a&Reg)].
- destruct(YyY s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
account_row _ Tables Member Slot)as(top&actual&Top&_&Id& (_&Size&_) &Ready&_).
assert(Same:actual=r)by exact(Ya8 s top hp actual r Ready(proj1 Row)Id).
subst actual;change(Yau r=20)in Size.
pose proof(Floor account_row _ Member Slot)as Bound.
pose proof Row as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(Small:w2n key+Yau r+7<=w2n(Yx r))by lia.
exact(proj2(YdCt s(Yx r)hp _ _ _ pos _ key _ _ Layout End Align(or_introl Small))).
- exact(YguF s bs tx m f a key account_row hp r Reg Member eq_refl Slot Ptr(proj1 Row)).
Qed.
Definition Yj6Y {F}(s:state 64 F)bs tx key:=FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
Ya s(strlit "addr")key/\Yj6R s bs tx key.
End QMM.
Module QcpU.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QjS QZ Qaj0 Qb9 QME QWp Qbh QaI QTW QN Qaq Qas QaQ Qae Qea QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yj6Z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yj6R s bs tx key ->Yj6R t bs tx key.
Proof.
intros R H Next Grow D B W(Ix&Floor&Links&h&r&Old&Field&Linked&Q).
pose proof R as(top&_&_&_&Ptr&_&Hi&Low&Tx&Fence&Msg&First&_).
unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros k Fit;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Carry:forall spec q,List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx q) ->YaP s hp q ->YaP t stop q).
{ intros spec q InQ Cell Live.
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec _ R InQ Cell)as(top&actual&_&_&Id&_&Ready&Away).
assert(Eq:actual=q)by exact(Ya8 s top hp actual q Ready(proj1 Live)Id);subst actual.
apply(YqF t hp stop q Grow).
apply(Yeq s t hp q Live D B).
intros b len a Seg[L E].
pose proof Live as((Base&Wi&Str&Rep) &_).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88))by(left;left;right;right;right;right;right;auto).
specialize(Away _ _ b len P Seg);unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia. }
refine(conj(YddY s t bs pl rows n bo arr tx log builder msg fence first hp stop R Ix H Next Grow D B W)(conj _(conj _ _))).
- apply(YhK s t tx Floor);intros spec I;exact(Cells _(transaction_field_fits spec I)).
- intros spec I;destruct(Links spec I)as(cap&q&P&S&Tr).
unfold Yo in P;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Next|split;[rewrite Cells by exact(transaction_field_fits spec I);exact S|exact(Carry spec q I S Tr)]].
- exists stop,r;split;[exact Next|split;[rewrite Cells by lia;exact Field|]].
exact(conj(Carry(Build_record_table 16 20 24 32)r(or_intror(or_introl eq_refl))Field Linked)
(Yf2l hp stop r key Q Grow)).
Qed.
End QcpU.
Module QM7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import finite_map.
Import QU QcpU QME QMM Qwq Qbo.
Open Scope N_scope.
Definition Yj6a {F}(s:state 64 F)key:=exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yj6R s bs tx key.
Lemma Yj6b {F}(z en:state 64 F)bo key hp stop:Yikm z bo ->Yj6a z key ->table_heap_frame z en hp stop ->Ya en(strlit "addr")key ->exists bs tx k,Yj6Y en bs tx k.
Proof.
intros(base&pl&rows&n&arr&other&log&buf&msg&fence&first&_&R)
(bs&tx&Bg&Tg&Index) [H Next Al Span B T D E Words]Addr.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
exists bs,tx,key;unfold Yj6Y;rewrite B,T.
refine(conj Bg(conj Tg(conj Addr(Yj6Z z en bs pl rows n bo arr tx log _ msg fence first hp stop key R H Next(proj1 Span)D E _ Index)))).
intros a _ Fit;exact(Words a Fit).
Qed.
End QM7.
Module QcpV.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QjS QT QU QZ QaH QQ QeI Qac QME QWp Qcn Qoy Qbh QaI QbLd QN Qaq Qas QaQ Qae Qea QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
 
Theorem Yj6c {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr base off hp row key ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->
(base=bs/\off=72 \/base=tx/\off=8) ->Yo s hp ->Yan s base off(Yx row) ->YaP s hp row ->mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Ya en(strlit "t")(Yx row) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->YbZ t bs tx ->Yj6R s bs tx addr ->Yj6R t bs tx addr.
Proof.
intros R Which H Slot Row M Entry Exit T K V Run Keep Reads(_&Floor&Links&h&r&Old&Field&Linked&Q).
pose proof R as(top&_&_&_&Ptr&_&Hi&_&Tx&Fence&Msg&First&_).
unfold Yo in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(Yhw(Yi guestFn_htab_set)en fin(w2n hp)ret(proj1 Me)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj He(conj(N.le_refl _)Hi)))Run)as(stop&Next&Grow&_).
assert(Stop:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Next).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Cells:forall n,n+8<=72 ->Yj t tx n=Yj s tx n).
{ intros k Fit;unfold Yj;apply Keep;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Carry:forall spec q,List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx q) ->YaP s hp q ->YaP t stop q).
{ intros spec q InQ Diff Cell Live.
pose proof(YBD _ _(YfuT s bs pl rows n bo arr tx log builder msg fence first
hp spec q R H InQ Diff Cell(proj1 Live)base off row Which Slot Row))as Apart.
apply(YqF t hp stop q Grow).
apply(Yeq s t hp q Live).
- rewrite(f_equal(@memaddrs 64 F)Exit:memaddrs t=memaddrs fin),D;exact(f_equal(@memaddrs 64 F)Entry:memaddrs en=memaddrs s).
- rewrite(f_equal(@be 64 F)Exit:be t=be fin),B;exact(f_equal(@be 64 F)Entry:be en=be s).
- intros b len a Seg Within.
destruct(proj1 Live)as(L&W&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents L Wide b len Seg)as(Low&Len&Top).
rewrite(f_equal(@memory 64 F)Exit:memory t=memory fin),<-(f_equal(@memory 64 F)Entry:memory en=memory s).
exact(Ykr en fin hp row key(n2w 1)ret(proj1(Yib s en hp row Entry Row))He Hi Me T K V Run b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Within). }
refine(conj Reads(conj _(conj _ _))).
- apply(YhK s t tx Floor);intros spec I;exact(Cells _(transaction_field_fits spec I)).
- intros spec I;destruct(N.eq_dec(record_offset spec)8)as[Eq|Ne].
+destruct(proj1 Reads)as(cap&q&P&S&Tr&_).
exists cap,q;rewrite Eq;exact(conj P(conj(proj2 S)Tr)).
+destruct(Links spec I)as(cap&q&P&S&Tr).
unfold Yo in P;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Stop|split;[rewrite Cells by exact(transaction_field_fits spec I);exact S|exact(Carry spec q I Ne S Tr)]].
- exists stop,r;split;[exact Stop|split;[rewrite Cells by lia;exact Field|]].
exact(conj(Carry(Build_record_table 16 20 24 32)r(or_intror(or_introl eq_refl))ltac:(discriminate)Field Linked)
(Yf2l hp stop r addr Q Grow)).
Qed.
End QcpV.
Module QcpW.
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
Import Qeb QaA Qaiy Qar QT QU QnK QQ QME QcpV QnS QaI QN Qas QaQ QXJ QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Marks.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:Qar.builder_region)(msg fence first addr:word 64).
Local Abbreviation R:=(Yao x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).
Local Abbreviation P:=(fun st=>Yj6R st bs tx addr).
Lemma Yj6d a:R ->mapped x ->Ye6 x tx 8 20 a ->Ya x(strlit "addr")a ->evaluate(YdZ 8 "addr",x)=(None,y) ->P x ->P y.
Proof.
intros Rm Mx Q A Mark I.
pose proof I as((_&Bl) &_).
pose proof Rm as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof Q as(h&item&Ptr&Field&Linked&_).
destruct(Ylk x y 8 "addr" tx(Yx item)a(proj1 Mx)Ts Field A Mark)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yj6c x y en fin bs pl rows n bo arr tx log builder msg fence first addr tx 8 h item a ret
Rm(or_intror(conj eq_refl eq_refl))Ptr Field Linked Mx Entry Exit T K V Body _ _ I).
- intros c;apply(Yfa8 x y bs tx msg fence first owns(Build_record_table 8 20 24 32) "addr" a Rm(or_introl eq_refl)Mx A Mark tx 72 c);left;right;auto.
- pose proof(Y6K x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(Yg9Q x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exists hp,r;auto|exact By].
Qed.
Lemma Yj6e a v:R ->mapped x ->Ye6 x bs 72 20 a ->Ya x(strlit "addr")a ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Proof.
intros Rm Mx Q A Mark I.
pose proof I as((Ac&_) &_).
pose proof Rm as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof Q as(h&item&Ptr&Field&Linked&_).
destruct(YoV x y bs(Yx item)v(proj1 Mx)Bs Field Mark)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
refine(Yj6c x y en fin bs pl rows n bo arr tx log builder msg fence first addr bs 72 h item key ret
Rm(or_introl(conj eq_refl eq_refl))Ptr Field Linked Mx Entry Exit T K V Body _ _ I).
- intros c;apply(Yfa9 x y bs tx msg fence first owns v Rm Mx Mark tx 72 c);left;right;auto.
- pose proof(YddV x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
destruct(Yg9R x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Ay|exists hp,r;auto].
Qed.
End Marks.
End QcpW.
Module QcpX.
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
Import QbI Q1O QSa Qbbb QT QU Qav Qan Qaj QOL Qmj Qd6 QQ QbS Qc5 Qab Qai QOQ QJ Qgl Qah QME QcpU QcpW Qfc QnS Qaa QaI QNe QN Qqq QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yj6f input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yj6R s bs tx key ->Yao t bs pl rows n bo arr tx log builder msg fence first/\ Yj6R t bs tx key.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(fun st=>Yj6R st bs tx key)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Seed).
- intros x y R E I;exact(Yj6S x y bs tx key(f_equal(@Yy HostMemory.HostMemory)E)
(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I).
- intros x y addr R _ Mx Q A Mark I.
exact(Yj6d x y bs pl rows n bo arr tx log builder msg fence first key addr R Mx Q A Mark I).
- intros x y addr v R _ Mx Q A Mark I.
exact(Yj6e x y bs pl rows n bo arr tx log builder msg fence first key addr v R Mx Q A Mark I).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
exact(Yj6Z x y bs pl rows n bo arr tx log builder msg fence first hp next key Rm H Hn(proj1 Span)Dom Be Keep I).
Qed.
Theorem Yj6g input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yj6R en bs tx target ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yao z bs pl rows n bo arr tx log builder msg fence first/\ Yj6R z bs tx target.
Proof.
intros D start Root U P Time Sponge Seed RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yi guestFn_get_account)en)as Visit.
destruct(Yd9T input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite Yv1 in Visit,Run,Root.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(Yj6f input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YnK en e _ _ _ _ eq_refl Tk)
(YnK en e _ _ _ _ eq_refl Bk)K(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yj6S en e bs tx target eq_refl eq_refl eq_refl Seed))as(Ry&Slot).
pose proof Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygax start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qav.Yae _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
split.
2:{ refine(Yj6Z y z bs pl rows n bo arr tx log builder msg fence first hp stop target Ry Ptr(fresh_new _ _ _ _ Out)(proj1(fresh_span _ _ _ _ Out))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_ Slot).
intros a Low High;exact(fresh_low _ _ _ _ Out a ltac:(lia)High). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YqZ y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YIi y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcpX.
Module QcpY.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Local Transparent Yh.
Definition YTW:=[strlit "journal";strlit "journal_cap";strlit "sk_buf";strlit "ws"].
Example name_keys_after_init:forallb(fun k=>forallb(Qag.entry_ok k Ydm)(functions guestAst))YTW=true/\
forallb(fun k=>keeps_key k Ydm commit&&keeps_key k Ydm clear_storage&&keeps_key k Ydm query)YTW=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yh.
Lemma Yj6h(p:prog 64)(s t:S)r k:List.In k YTW ->keeps_key k Ydm p=true ->code s=Yh ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I Safe C Run;pose proof(proj1 name_keys_after_init)as All;rewrite List.forallb_forall in All.
exact(Yar _ _(All k I) (p,s)C Safe _ _ Run).
Qed.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj6i(s:S):Pk s ->Yikm s bo.
Proof.
intros((RM&_) &_& (J&_) &_).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj J RM).
Qed.
Lemma Yj6j(s:S):Pk s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx).
Proof. intros((RM&_) &_);destruct RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_);exact(conj B T). Qed.
Lemma Yj6k(s:S):Pk s ->Yil4 s.
Proof.
intros P b x B T;destruct(Yj6j s P)as(Bs&Ts).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct P as((_&Ix&Fl&Lk) &_);exact(conj Ix(conj Fl Lk)).
Qed.
 
Definition heap_key(s:S)(key:word 64):=w2n key+27<=w2n bs+80 \/YiO s bs tx msg fence first key.
Definition Yj6l(key:word 64):=w2n Yz<=w2n key/\w2n key+20<=dimword 64.
Lemma Yj6m(s:S)key:Key s key ->heap_key s key \/Yj6l key.
Proof. intros[[L|H]|R];[left;left;exact L|right;exact H|left;right;exact R]. Qed.
Lemma Yj6n(s:S)key:Pk s ->heap_key s key ->Yj6O s key.
Proof.
intros P K;destruct(Yj6j s P)as(Bs&Ts);exists bs,tx.
refine(conj Bs(conj Ts(conj(proj1(proj2(proj1 P)))_))).
destruct K as[L|R];[now left|right;exists msg,fence,first;exact R].
Qed.
Lemma Yj6o(s:S)key:Pk s ->heap_key s key ->Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key.
Proof.
intros P K;destruct(Yj6j s P)as(Bs&Ts).
exact(Yj6P s bo key bs tx(Yj6i s P)(Yj6n s key P K)Bs Ts).
Qed.
Lemma Yj6p(s:S)key:Pk s ->heap_key s key ->Ya s(strlit "addr")key ->Yj6R s bs tx key.
Proof.
intros P K Addr;destruct(Yj6j s P)as(Bs&Ts).
refine(Yj6X s bo bs tx key(Yj6i s P)(conj Bs(conj Ts(conj Addr(conj(Yj6k s P)_))))).
pose proof(proj1(proj1 P))as(_&_&_&_&_&_&_&BT&_).
destruct K as[L|R];[left;lia|right;exists msg,fence,first;exact R].
Qed.
 
Theorem Yj6q(s t:S):Pk s ->Ybv t bs pl rows n bo arr tx log builder msg fence first ->Y7 t bs tx msg fence first O ->
(forall k,List.In k YTW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->exists top,Yo t top/\w2n hp<=w2n top) ->
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
(forall b len a,YZ item b len ->w2n arr+128<=w2n b ->YB b len a ->memory t a=memory s a) ->Pk t.
Proof.
intros P Ix Own Names Dom Byte Heap Early High.
pose proof(Yj6I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P)as(WsLow&WsTop).
pose proof(Yj6K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Layout P)as Pre.
destruct P as(_&_& (J&Cap&Sk) & (hp&H&Al&Lim&Low&C) &Place).
destruct Layout as(_&_&_&_&_&_&Seg&_).
destruct(Heap hp H)as(top&Top&Grow).
split;[exact Ix|split;[exact Own|split;[|split]]].
- unfold Yj6F.
split;[rewrite Names by(cbn;tauto);exact J|split;[rewrite Names by(cbn;tauto);exact Cap|]].
unfold sk_key in*;rewrite Names by(cbn;tauto);exact Sk.
- destruct Own as(h&_&_&_&Ptr&A&Max&_).
unfold Yo in Ptr,Top;rewrite Top in Ptr;injection Ptr as<-.
exists top;refine(conj Top(conj A(conj Max(conj Low _)))).
refine(Yiz s t hp top ws item C Grow(Names(strlit "ws")ltac:(cbn;tauto))Dom Byte _).
intros b len a Reg Cell;destruct Reg as[(-> & ->)|I].
+apply Early;unfold YB in Cell;lia.
+destruct(Seg b len I)as[Lo|Hi];[|exact(High b len a I Hi Cell)].
apply Early;[|unfold YB in Cell;lia].
pose proof C as(_&_&_&Room&Ready).
pose proof(YtY s hp item Ready b len I);unfold YB in Cell;lia.
- refine(Yhe s t ws bs item _ pl rows n bo arr tx log builder msg fence first Pre Place _).
intros a L U;apply Early;lia.
Qed.
Theorem Yj6r(s t:S)hp top:Pk s ->table_heap_frame s t hp top ->
(forall k,List.In k YTW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pk t.
Proof.
intros P H Names.
pose proof H as[Ptr Next Al Span Bp Tp Dom Byte Keep].
pose proof P as((RM&Ix&Fl&Lk) &Own&_).
pose proof(Yxy s t bs tx msg fence first hp top H)as Move.
assert(Zero:w2n(n2w 0:word 64)+27<=w2n bs+80).
{ pose proof(Yj6I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P);change(w2n(n2w 0:word 64))with 0;lia. }
set(q:=set_locals(FEMPTY|+(strlit "addr",ValWord(n2w 0)))s).
assert(Pq:Pk q)by exact(Yj6H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s q eq_refl eq_refl eq_refl P).
assert(Index:Yj6R s bs tx(n2w 0)).
{ refine(Yj6S q s bs tx _ eq_refl eq_refl eq_refl(Yj6p q _ Pq _ _)).
- left;exact Zero.
- unfold Ya,q;cbn[set_locals locals];now rewrite FLOOKUP_UPDATE. }
pose proof(Yj6Z s t bs pl rows n bo arr tx log builder msg fence first hp top(n2w 0)RM Ptr Next(proj1 Span)Dom Byte(fun a _=>Keep a)Index)as(Ix' &Fl' &Lk' &_).
assert(Roof:w2n bs<=w2n hp).
{ destruct RM as(h&_&_&_&Hh&_&_&A1&A2&A3&A4&A5&_).
unfold Yo in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;lia. }
refine(Yj6q s t P(conj(proj1(Move _ RM))(conj Ix'(conj Fl' Lk'))) (proj1(Move _ Own))Names Dom Byte _ _ _).
- intros h Hh;unfold Yo in Hh,Ptr;rewrite Ptr in Hh;injection Hh as<-;exists top;exact(conj Next(proj1 Span)).
- intros a _ U;apply Keep;lia.
- intros b len a I _ Cell;apply Keep.
destruct P as(_&_&_& (h&Hh&_&_&_&C) &_).
unfold Yo in Hh,Ptr;rewrite Ptr in Hh;injection Hh as<-.
pose proof C as(_&_&_&_&Ready).
pose proof(Yde s hp item b len Ready I);unfold YB in Cell;lia.
Qed.
End Steps.
End QcpY.
Module QcpZ.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA QgK.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY.
Section Calls.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj6s p k:p=commit \/p=clear_storage \/p=query ->List.In k YTW ->keeps_key k Ydm p=true.
Proof.
intros P I;pose proof(proj2 name_keys_after_init)as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite Bool.andb_true_iff in A;destruct A as((A&B) &C).
destruct P as[->|[->| ->]];assumption.
Qed.
Lemma Yj6t(s t:S):Pk s ->history_relocation_step log s t bs tx msg fence first ->forall b len a,YZ item b len ->w2n arr+128<=w2n b ->YB b len a ->memory t a=memory s a.
Proof.
intros(_&Own&_)Step b len a I Hi Cell.
destruct Layout as(_&Buffer&_&_&Below&_&_&Sub).
exact(proj2(Step O Own)b len(Sub b len(or_intror(or_intror I)))ltac:(lia)a Cell).
Qed.
Theorem Yj6u(s t:S)key ret:mapped s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P Addr K Run.
pose proof P as((RM&Ix&Fl&Lk) &Own& (J&Cap&Sk) & (h&Hp&_&Lim&_) &_).
pose proof Layout as(Order&_&Before&After&_).
pose proof RM as(_&_&_&_&_&_&_&BT&_).
assert(Mode:YoB tx key \/YiO s bs tx msg fence first key).
{ destruct K as[[L|H]|R];[left;left;lia|left;right;exact H|now right]. }
destruct(YgzS s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Mode Run)as(RM' &Ix' &Fl' &Lk' &Pass&_&Early).
assert(Step:history_transfer_step log s t bs tx msg fence first).
{ destruct Mode as[Low|Res].
- exact(history_covered_account_commit s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Low Run).
- exact(Yj6M s t bs pl rows n bo arr tx log builder msg fence first ret key
M RM Ix Fl Lk Order Sk Before After J Cap Addr Res Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact(proj2 Step)].
refine(Yj6q O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P(conj RM'(conj Ix'(conj Fl' Lk'))) (Pass O Own)_ Dom Byte _ _(Yj6t s t P(proj2 Step))).
- intros k I;exact(Yj6h commit s t _ k I(Yj6s _ k(or_introl eq_refl)I)(proj1 M)Run).
- intros q Hq;unfold Yo in Hq,Hp;rewrite Hp in Hq;injection Hq as<-.
destruct(Yhw commit s t(w2n h)ret(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ h(conj Hp(conj(N.le_refl _)Lim)))Run)as(top&Top&Grow&_).
exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.
Theorem Yj6v(s t:S)ret:mapped s ->Pk s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P Run.
pose proof P as((RM&Ix&Fl&Lk) &Own& (J&Cap&Sk) & (h&Hp&_&Lim&_) &_).
pose proof Layout as(Order&_&Before&After&_).
destruct(YgzQ s t bs pl rows n bo arr tx log builder msg fence first ret
M RM Ix Fl Lk Order Sk Before After J Cap Run)as(RM' &Ix' &Fl' &Lk' &_&Early).
pose proof(history_covered_destroy_storage s t bs pl rows n bo arr tx log builder msg fence first ret
M RM Ix Fl Lk Order Sk Before After J Cap Run)as(_&Step).
pose proof Step as Pass.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact Pass].
refine(Yj6q O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P(conj RM'(conj Ix'(conj Fl' Lk'))) (proj1(Pass O Own))_ Dom Byte _ _(Yj6t s t P Step)).
- intros k I;exact(Yj6h clear_storage s t _ k I(Yj6s _ k(or_intror(or_introl eq_refl))I)(proj1 M)Run).
- intros q Hq;unfold Yo in Hq,Hp;rewrite Hp in Hq;injection Hq as<-.
destruct(Yhw clear_storage s t(w2n h)ret(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ h(conj Hp(conj(N.le_refl _)Lim)))Run)as(top&Top&Grow&_).
exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.
Theorem Yj6w input ctxt initial k caller(s t:S)key ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start Yeu caller ->reached Yb4 caller query s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(query,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->Pk s ->Ya s(strlit "addr")key ->Key s key ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros D start Root At U Saved Run Time Work P Addr K.
pose proof(YdWx start caller s(evaluate_decls_functions _ guestAst initial D)Root At)as Source.
pose proof(YP _ _(evaluate_decls_functions _ guestAst initial D:code start=Yh)_ _ Source)as Code.
pose proof P as((RM&Ix&Fl&Lk) &Own&_&_&Place).
pose proof Layout as(_&_&_&_&_&Sponge&_).
assert(Kind:account_key_phase true s tx key/\YeW s bs key \/Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key).
{ destruct(Yj6m bs tx msg fence first s key K)as[H|(Hi&Fit)].
- right;exact(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P H).
- left;split;[left;exact(conj(proj1 Ix)(conj Hi Fit))|left;exact(conj(proj2 Ix)(conj Hi Fit))]. }
assert(Next:Ybv t bs pl rows n bo arr tx log builder msg fence first).
{ destruct(Yj6m bs tx msg fence first s key K)as[H|Hi].
- destruct(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)as(Kt&Kb).
destruct(Yj6f input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Source U Saved Run Time Sponge key Kt Kb Addr RM(Yj6p O ws item bs pl rows n bo arr tx log buf msg fence first s key P H Addr))as(RM' &Ix' &Fl' &Lk' &_).
exact(conj RM'(conj Ix'(conj Fl' Lk'))).
- exact(Qm5.YfvK input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key
D Source U Saved Time(proj1 P)Sponge Addr(or_intror Hi)Run). }
pose proof(history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Source U Saved Run Time Sponge key Kind Addr RM)as Move.
destruct(YivS input ctxt initial k caller s t ret lower ws item _ bs pl rows n bo arr tx log builder msg fence first
D Root At U Saved Run Time Work Sponge key Kind Addr(Yj6K O ws item bs pl rows n bo arr tx log buf msg fence first s Layout P)Place)as(Place' &Live' &_).
split.
2:{ assert(BsKey:w2n bs+80<=w2n(YE bs)).
{ apply YlR;pose proof RM as(hq&_&_&_&_&_&Cap&B1&B2&B3&B4&B5&_);lia. }
intros X R;destruct(Move X R)as(R2&Still);split;[exact R2|].
intros b len I(_&Hi)p Cell;apply Still;split;[unfold YB in Cell;lia|exists b,len;exact(conj I Cell)]. }
refine(conj Next(conj(proj1(Move O Own))(conj _(conj Live' Place')))).
destruct P as(_&_& (J&Cap&Sk) &_).
assert(Names:forall g,List.In g YTW ->FLOOKUP(globals t)g=FLOOKUP(globals s)g)by(intros g I;exact(Yj6h query s t _ g I(Yj6s _ g(or_intror(or_intror eq_refl))I)Code Run)).
unfold Yj6F,sk_key in*;rewrite !Names by(cbn;tauto);auto.
Qed.
End Calls.
End QcpZ.
Module Qcpa.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qbq Qbd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ QaH QcmM QcmS QcmN Qa9 Qcp Qo0 QWp QtF QuY Qb9.
Local Fixpoint nodes(p:prog 64):nat:=match p with Seq a b|If _ a b=>Datatypes.S(nodes a+nodes b)%nat|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>Datatypes.S(nodes b)|_=>O end.
Section Sites.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
 
Definition set_operands(s:S):=exists hp o row r key value,Yo s hp/\List.In row(owner_rows o) /\
Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) /\
YaP s hp r/\YivT r hp key/\
Ya s(strlit "t")(Yx r) /\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Definition Yj6x(s:S):=exists tab,Yj s tx 32=Word tab/\Ya s(strlit "t")tab.
 
Lemma Yj6y(s:S)key:Pk s ->Key s key ->
(exists hp r,Yo s hp/\Yan s tx 8(Yx r) /\YaP s hp r/\Yau r=20/\YivT r hp key) /\
(exists hp r,Yo s hp/\Yan s bs 72(Yx r) /\YaP s hp r/\Yau r=20/\YivT r hp key).
Proof.
intros P K;destruct(Yj6m bs tx msg fence first s key K)as[H|H].
- destruct(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)as((h1&r1&H1&S1&R1&B1&Q1) & (h2&r2&H2&S2&R2&B2&Q2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|right;assumption]]]]).
- destruct(proj1(proj2(proj1 P)))as((h1&r1&H1&S1&R1&B1) & (h2&r2&H2&S2&R2&B2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|]]]]);left;right;[rewrite B1|rewrite B2];exact H.
Qed.
Lemma Yj6z(s:S)key value tab:Pk s ->Key s key ->(Yj s tx 8=Word tab \/Yj s bs 72=Word tab) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V.
destruct(Yj6y s key P K)as((h1&r1&H1& (_&S1) &R1&_&Q1) & (h2&r2&H2& (_&S2) &R2&_&Q2)).
destruct Field as[F|F].
- change(Yj s tx 8=Word(Yx r1))in S1;rewrite S1 in F;injection F as<-.
exists h1,transaction_fields,(Build_record_table 8 20 24 32),r1,key,value.
split;[exact H1|split;[left;reflexivity|split;[exact S1|split;[exact R1|split;[exact Q1|exact(conj T(conj Ky V))]]]]].
- change(Yj s bs 72=Word(Yx r2))in S2;rewrite S2 in F;injection F as<-.
exists h2,block_fields,YaF,r2,key,value.
split;[exact H2|split;[apply in_or_app;right;left;reflexivity|split;[exact S2|split;[exact R2|split;[exact Q2|exact(conj T(conj Ky V))]]]]].
Qed.
Lemma Yj70(s:S)key:Pk s ->Key s key ->exists hp r,Yo s hp/\Yj s tx 16=Word(Yx r) /\YaP s hp r/\Yau r=20/\YivT r hp key.
Proof.
intros P K;pose proof(proj1 P)as(RM&_&Floor&Links).
assert(In2:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Links _ In2)as(hp&r&Hp&Slot&Row).
change(Yj s tx 16=Word(Yx r))in Slot.
pose proof RM as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&Ts&_&Fresh&_&Group&_).
assert(Width:Yau r=20).
{ destruct(Ybn s tx tx_rows fresh _ Fresh In2)as(pre&actual&post&Ord& (Slot2&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(Ya8 s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(Yj s tx 16=Word(Yx actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,r;split;[exact Hp|split;[exact Slot|split;[exact Row|split;[exact Width|]]]].
destruct(Yj6m bs tx msg fence first s key K)as[L|L];[|left;right;rewrite Width;exact L].
right;set(z:=set_locals(locals s|+(strlit "addr",ValWord key))s).
assert(Pz:Pk z)by exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s z eq_refl eq_refl eq_refl P).
assert(Kz:heap_key bs tx msg fence first z key)by(destruct L as[L|(Al&owns&RO&Own)];[now left|right;split;[exact Al|exists owns;exact(conj(YSB s z bs tx msg fence first owns RO eq_refl eq_refl eq_refl)Own)]]).
assert(Az:Ya z(strlit "addr")key)by(unfold Ya,z;change(FLOOKUP(locals s|+(strlit "addr",ValWord key))(strlit "addr")=Some(ValWord key));rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yj6p O ws item bs pl rows n bo arr tx log buf msg fence first z key Pz Kz Az)as(_&_&_&hq&q&Hq&SlotQ&RowQ&Query).
change(Yo s hq)in Hq;change(Yj s tx 16=Word(Yx q))in SlotQ.
unfold Yo in Hq,Hp;rewrite Hp in Hq;injection Hq as<-.
assert(Eq:r=q).
{ apply(Ya8 s hp hp r q(proj1 Row)(proj1(YhF z s hp q eq_refl eq_refl eq_refl RowQ))).
rewrite Slot in SlotQ;now injection SlotQ. }
rewrite Eq;exact Query.
Qed.
Lemma Yj71(s:S)key value tab:Pk s ->Key s key ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V;destruct(Yj70 s key P K)as(hp&r&Hp&Slot&Row&_&Query).
rewrite Slot in Field;injection Field as<-.
exists hp,transaction_fields,(Build_record_table 16 20 24 32),r,key,value.
split;[exact Hp|]. split;[right;left;reflexivity|]. split;[exact Slot|].
split;[exact Row|split;[exact Query|exact(conj T(conj Ky V))]].
Qed.
Lemma Yj72(s:S)value tab:Pk s ->Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P Field T Ky V;pose proof(proj1 P)as(RM&_&Floor&Links).
assert(In3:List.In(Build_record_table 24 52 56 32)tx_rows)by(right;right;left;reflexivity).
destruct(Links _ In3)as(hp&r&Hp&Slot&Row).
pose proof(Floor _ _ In3 Slot)as Above.
change(Yj s tx 24=Word(Yx r))in Slot.
rewrite Slot in Field;injection Field as<-.
pose proof RM as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&Ts&_&Fresh&_&Group&_).
assert(Width:Yau r=52).
{ destruct(Ybn s tx tx_rows fresh _ Fresh In3)as(pre&actual&post&Ord& (Slot2&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(Ya8 s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(Yj s tx 24=Word(Yx actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,transaction_fields,(Build_record_table 24 52 56 32),r,(YE bs),value.
split;[exact Hp|]. split;[exact In3|]. split;[exact Slot|]. split;[exact Row|].
split;[|exact(conj T(conj Ky V))].
left;left;left;rewrite Width;destruct Layout as((_&Hi) &_);lia.
Qed.
End Sites.
End Qcpa.
Module Qcpb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qds Qbu QacN QdN Qah Qao Qa4 Qbg QQ Qab Qaa QacO.
Open Scope N_scope.
Local Opaque evaluate.
 
Section Check.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee nested:funname->bool).
Fixpoint nested_check(p:prog 64):bool:=if excludes_site mark allow p then true else negb(mark p) &&match p with|Dec _ _ _ b=>nested_check b|Seq a b=>nested_check a&&nested_check b&&(excludes_site mark allow b||YeN leaf callee a)
|If _ a b=>nested_check a&&nested_check b|While _ b=>nested_check b&&ordinary_with_bytes b&&YeN leaf callee b|DecCall _ _ f _ b=>(allow f||nested f) &&(excludes_site mark allow b||callee f) &&nested_check b|Call(Some(_,None))f _=>allow f||nested f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Section Raw.
Variable L:state 64 F->Prop.
Hypothesis same:forall s t,Yy t=Yy s ->L s ->L t.
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start L p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcF root start L p f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->YN p f args ->reached root start p u ->QJ.entry_call u f args body ls rt ->L u ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
End Raw.
Hypothesis transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Hypothesis leaves:forall q,leaf q=true ->Yd0 root start P q.
Hypothesis calls:forall q f args,callee f=true ->YN q f args ->YcF root start P q f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->YN p f args ->reached root start p u ->QJ.entry_call u f args body ls rt ->P u ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
End Check.
 
Definition broken(r:option(result 64)):Prop:=r=Some Error \/r=Some TimeOut.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma Yj73 {F} p(s:state 64 F)q u:child_run p s q u ->broken(fst(evaluate(q,u))) ->broken(fst(evaluate(p,s))).
Proof.
intros Edge Bad;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H, (proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in Bad.
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact Bad.
- destruct(evaluate(p,s))as[[res|]next];[exact Bad|destruct Bad;discriminate].
- rewrite H;exact Bad.
- rewrite H. cbn[ValWord]. destruct(negb _);exact Bad.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next];[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2. destruct H3 as[->| ->];exact Bad.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1.
rewrite(proj2(bool_decide_spec _)H2),H3. exact Bad.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_))as[rr finish];exact Bad.
Qed.
Lemma Yj74 {F} root(start:state 64 F)p s:reached root start p s ->broken(fst(evaluate(p,s))) ->broken(fst(evaluate(root,start))).
Proof. induction 1;[auto|intro B;exact(IHreached(Yj73 _ _ _ _ H0 B))]. Qed.
 
Theorem Yj75 {F} root(start:state 64 F)p u f args body ls rt:
~broken(fst(evaluate(root,start))) ->reached root start p u ->YN p f args ->QJ.entry_call u f args body ls rt ->exists r t,evaluate(body,set_locals ls(dec_clock u))=(Some r,t) /\
((exists v,r=panSem.Return v) \/(exists tag v,r=Exception tag v) \/exists e,r=FinalFFI e).
Proof.
intros Good At Here Enter.
assert(Fine:~broken(fst(evaluate(p,u))))by(intro B;exact(Good(Yj74 _ _ _ _ At B))).
destruct(evaluate(body,set_locals ls(dec_clock u)))as[r t]eqn:Run.
destruct r as[r|].
2:{ exfalso;apply Fine;left.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;resume_entry Enter;rewrite Run;reflexivity. }
exists r,t;split;[reflexivity|].
destruct r;eauto;exfalso;apply Fine.
all:destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;resume_entry Enter;rewrite Run;first[left;reflexivity|right;reflexivity].
Qed.
End Qcpb.
Module Qcpc.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qda QaxC QaB Qbe QbB Qaai Qfc Qbs Qci.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb.
Import QgU Q0V QQ2 Q3a Qi5 QbL4 QaxF QIu Qiw Qcaz QIW Qax Qbj Qdu QgV QbN SiteTracker.
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation deleter:=(Yi guestFn_htab_del).
Definition Yj76(p:prog 64) :=match p with Dec a One _(Dec b One _(DecCall k One f _(Seq _(Dec _ One _ _)))) =>bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
|_=>false end.
Definition Yj77:=Eval vm_compute in call_closure 5000[] (Qci.callees jset).
Definition Yj78:=Eval vm_compute in call_closure 5000[] (Qci.callees jdel).
Definition without(names:list funname)(f g:funname):=existsb(fun k=>bool_decide(k=g))names&&negb(bool_decide(g=f)).
Local Abbreviation outside_set:=(without Yj77(strlit "htab_set")).
Local Abbreviation outside_del:=(without Yj78(strlit "htab_del")).
Example journal_unique_checks:
(forallb(YaG YFT outside_set)(functions guestAst)=true/\
forallb(fun f=>membc f Yj77)(Qci.callees jset)=true/\
forallb(fun g=>forallb(fun f=>membc f Yj77)(Qci.callees(bodyof g)))Yj77=true/\
forallb(separated YFT outside_set)(subs jset)=true/\
forallb(fun g=>forallb(separated YFT outside_set)(subs(bodyof g)))Yj77=true/\
YFT setter=true) /\
(forallb(YaG Yj76 outside_del)(functions guestAst)=true/\
forallb(fun f=>membc f Yj78)(Qci.callees jdel)=true/\
forallb(fun g=>forallb(fun f=>membc f Yj78)(Qci.callees(bodyof g)))Yj78=true/\
forallb(separated Yj76 outside_del)(subs jdel)=true/\
forallb(fun g=>forallb(separated Yj76 outside_del)(subs(bodyof g)))Yj78=true/\
Yj76 deleter=true) /\
excludes_site Yj76 outside_del YeMC=true/\
outside_del(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yj79 {F}(en u v:state 64 F):code en=Yh ->reached jset en setter u ->reached jset en setter v ->u=v.
Proof.
destruct journal_unique_checks as((Closed&Cr&Cc&Sr&Sc&Mark) &_).
intros C A B;exact(Yigx YFT outside_set Closed jset en Yj77 _ u v C Cr Cc Sr Sc Mark A B).
Qed.
Theorem Yj7A {F}(en u v:state 64 F):code en=Yh ->reached jdel en deleter u ->reached jdel en deleter v ->u=v.
Proof.
destruct journal_unique_checks as(_& (Closed&Cr&Cc&Sr&Sc&Mark) &_).
intros C A B;exact(Yigx Yj76 outside_del Closed jdel en Yj78 _ u v C Cr Cc Sr Sc Mark A B).
Qed.
Section Journal.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
 
Theorem packet_journal(s z:S)hp next count:Pk s ->Yo s hp ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->globals z=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord count) ->memaddrs z=memaddrs s ->be z=be s ->Yxo s z hp log ->Pk z/\history_relocation_step log s z bs tx msg fence first/\
(forall off,off+8<=72 ->Yj z tx off=Yj s tx off).
Proof.
intros P Ptr Align Span Names Domain Byte Write.
pose proof P as((Tables&Reads&Floor&Links) &Own&_& (h&Hp&_) &_).
pose proof Layout as(_&_&Before&After&_).
assert(Eh:h=hp)by(unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr).
subst h.
assert(Stop:Yo z next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp next Tables Reads Ptr Stop Align Span Before After BG TG Domain Byte Write)as(TablesZ&ReadsZ).
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp next log YJ Tables Ptr Stop(proj1 Span)Region After Domain Byte(fun addr Low Away=>Write addr Low ltac:(lia)))as(Cells&RowFrame).
pose proof(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp next Tables Ptr Stop Align Span Before After BG TG Domain Byte Write)as Step.
split;[|split;[exact Step|exact Cells]].
refine(Yj6q O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P(conj TablesZ(conj ReadsZ(conj _(fun spec I=>RowFrame spec I(Links spec I)))))
(proj1(Step O Own))_ Domain Byte _ _(Yj6t O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P Step)).
- apply(YhK s z tx Floor);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
- intros k I;rewrite Names,!FLOOKUP_UPDATE;cbn[YTW List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
- intros q Hq;unfold Yo in Hq,Hp;rewrite Hp in Hq;injection Hq as<-;exists next;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[|lia].
pose proof Tables as(h2&_&_&_&Hp2&_&_&B1&B2&B3&B4&B5&_).
unfold Yo in Hp,Hp2;rewrite Hp in Hp2;injection Hp2 as<-;lia.
Qed.
Theorem Yj7B(s t z:S)tab key value ret:mapped s ->Pk s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->reached jset s setter z ->Pk z/\history_relocation_step log s z bs tx msg fence first/\
(forall off,off+8<=72 ->Yj z tx off=Yj s tx off) /\
Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value.
Proof.
intros M P T K V Run At.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
destruct(YDE jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Seen&_&_&_&Tz&Kz&Vz&Al&Span&_&Names&Dom&Byte&Write).
pose proof(Yj79 s z en(proj1 M)At Seen)as ->.
destruct(packet_journal s en hp next _ P Hp Al Span Names Dom Byte(fun a Low Away=>Write a(or_introl Low)Away))as(A&B&C).
exact(conj A(conj B(conj C(conj Tz(conj Kz Vz))))).
Qed.
Theorem Yj7C(s t z:S)tab key ret:mapped s ->Pk s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(jdel,s)=(Some(panSem.Return ret),t) ->reached jdel s deleter z ->Pk z/\history_relocation_step log s z bs tx msg fence first/\
(forall off,off+8<=72 ->Yj z tx off=Yj s tx off) /\Ya z(strlit "t")tab.
Proof.
intros M P T K Run At.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct journal_unique_checks as(_& (Closed&_&_&_&_&Mark) &Early&Getter).
pose proof(reached_root jdel s)as Root.
rewrite journal_delete_shape in Run,Root.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Root Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite<-journal_delete_shape in Next.
pose proof(YSR _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get)as Shape.
destruct(YHR v Shape)as(x&y& ->).
pose proof L as L0.
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
 
assert(Work:evaluate(YeMC,b)=(None,b) /\evaluate(YeMB,b)=(Some(panSem.Return ret),last)).
{ assert(Inside:reached(Seq YeMC YeMB)b deleter z).
{ pose proof At as At';rewrite journal_delete_shape in At'.
destruct(Ya2 _ _ _ _ At')as[(Bad&_)|(q&u&Edge&Tail)].
{ exfalso;apply(f_equal Yj76)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer Yj76 outside_del Closed _ _ _ _ _ _(proj1 M)E Getter)as Off end.
pose proof(YaU Yj76 outside_del Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yh)Off Tail);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Ev:evaluate(?p2,set_locals ?l2(dec_clock s))=(Some(panSem.Return ?w),?m) |- _=>lazymatch type of Tail with context[m]=>idtac end;destruct E as(vs' &Args' &L' &_);rewrite Args in Args';injection Args' as<-;rewrite L0 in L';injection L' as Eb El _;rewrite<-Eb,<-El,Get in Ev;injection Ev as Ew Em;rewrite<-Ew,<-Em in Tail end.
exact Tail. }
destruct(Ya2 _ _ _ _ Inside)as[(Bad&_)|(q&u&Edge&Tail)].
{ exfalso;apply(f_equal Yj76)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
{ pose proof(YaU Yj76 outside_del Closed _ _ _ _(proj1 Mb)Early Tail);congruence. }
match goal with E:evaluate(YeMC,b)=(None,?w) |- _=>rename E into Pass;assert(Eq:w=b)end.
{ clear -Pass;rewrite evaluate_eqn in Pass;cbn[YeMC evaluate_body]in Pass;destruct(eval b YeMA)as[[[test]| |]|]in Pass;try discriminate Pass;destruct(negb _)in Pass;rewrite evaluate_eqn in Pass;cbn[evaluate_body eval]in Pass;try congruence;destruct(_<=?_)in Pass;congruence. }
subst u;split;[exact Pass|].
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,Pass in Body;exact Body. }
destruct Work as(Pass&Work).
assert(Visit:reached jdel s YeMB b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Pass]).
destruct(YaD YeM8 YeM3 b last ret eq_refl Work)as(u&Guard&Tail).
destruct(YeM9 b u(n2w YbH)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &m&Nm&Room).
assert(Path:reached jdel s YeM3 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Lb:forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
{ intros k[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Tb:Ya b(strlit "t")tab)by(unfold Ya;rewrite Lb by(left;reflexivity);exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YeM4 jdel s b last hp log m tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact Hp)Lim ltac:(rewrite G;exact J)Nm Room Bound Tb Old Path Tail)as(c&fin&next&Seen&Pub&Last&_&Al&Range&Names&Domain&Byte&Protect&Locals).
destruct(YaD journal_increment(Seq Yfsd(panLang.Return(panLang.Const(n2w 0))))c fin ret eq_refl Pub)as(w&Inc&Rest).
assert(Nz:FLOOKUP(globals c)(strlit "journal_n")=Some(ValWord m))by(rewrite Names,FLOOKUP_UPDATE;exact Nm).
assert(E:w=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w)c).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval c(Op asm.Add[Var Global(strlit "journal_n");panLang.Const(n2w 1)])=Some(ValWord(m+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst w;set(w:=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w)c)in*.
assert(AtCall:reached jdel s Yfsd w)by(eapply reached_child;[eapply reached_child;[exact Seen|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yfsd _ w fin ret eq_refl Rest)as(after&Call&Fin).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs2&pc2&ls2&rt2&rv2&fin2&Args2&Look2&Ev2&_&_).
assert(ArgsEq:vs2=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;change(locals w)with(locals c)in Args2.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),!Lb in Args2 by(cbn;tauto).
unfold Ya in T,K;rewrite T,K in Args2;now injection Args2. }
subst vs2.
assert(Cw:code w=Yh)by exact(YP _ _(proj1 M)_ _ AtCall).
assert(Fn:FLOOKUP Yh(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One)))by(vm_compute;reflexivity).
pose proof Look2 as LL;unfold lookup_code in LL;rewrite Cw,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached jdel s deleter en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args2|split;[exact Look2|exact(YkH _ _ _ _ Call)]]]. }
pose proof(Yj7A s z en(proj1 M)At SiteEn)as ->.
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&Bb&_).
destruct(packet_journal s en hp next(m+n2w 1)%w P Hp Al Range)as(A&B&C).
- change(globals c|+(strlit "journal_n",ValWord(m+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(m+n2w 1)%w));now rewrite Names,G.
- change(memaddrs c=memaddrs s);rewrite Domain;exact D.
- change(be c=be s);rewrite Byte;exact Bb.
- intros a Low Away;change(memory c a=memory s a);rewrite(Protect a(or_introl Low)Away);exact(f_equal(fun m=>m a)Mem).
- exact(conj A(conj B(conj C eq_refl))).
Qed.
End Journal.
End Qcpc.
Module Qcpd.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QU QQ QgH QeI QaH QaI QbLd QbLc QJ1 QbLg QdC Qaq Qas QaQ Qae Qea QaW Qcp Qad.
Open Scope N_scope.
Local Lemma field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yj7D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx row) ->YaP s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YM7 s hp row key ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx q) ->YaP s hp q ->Yaw(YS bs pl rows n bo arr tx log builder fence first)q ->Yaw(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuT s bs pl rows n bo arr tx log builder msg fence first
hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(YfuR s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)as(Ready&Reads).
destruct(Yfue s t bs pl rows n bo arr tx log builder msg fence first
hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(YhK s t tx Floor);intros peer In;exact(Fields _(field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qcpd.
Module Qcpe.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc QcmN Qcpd QbLs QbLt Qi5 QWp QFF QSw Qeb QnK QcpW Qbeb Qcp Qbd Qiw.
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation record_read:=(Yi guestFn_record_pre_state_read).
Example name_keys_marks:forallb(fun k=>keeps_key k Ydm setter&&keeps_key k Ydm jset&&keeps_key k Ydm record_read)YTW=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj7E p k:p=setter \/p=jset \/p=record_read ->List.In k YTW ->keeps_key k Ydm p=true.
Proof.
intros P I;pose proof name_keys_marks as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite Bool.andb_true_iff in A;destruct A as((A&B) &C).
destruct P as[->|[->| ->]];assumption.
Qed.
 
Theorem Yj7F {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret X:let base:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first X ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->YaP s hp r ->Yo s hp ->YivT r hp key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first X/\
(exists stop,Yo t stop/\w2n hp<=w2n stop) /\
(forall b len a,base b len \/X b len ->YB b len a ->memory t a=memory s a).
Proof.
intros base RM RX Member Field Row H Q M T K V Run.
pose proof RM as(h&_&_&_&Ptr&Al&Cap&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Yij s bs tx msg fence first base X RM RX)as Both.
set(U:=fun b len=>base b len \/X b len)in*.
assert(BsR:U bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:U tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:U fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Q as[Q|Q].
{ destruct(Yf5f s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret
Both BsR TxR MsgR Member Field Row H Al Cap Q M T K V Run)as(stop&target&Next& (Grow&_) &_&_&_&Post&Keep).
split;[exact(YdY t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep]. }
destruct(Yf5d s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret(fun _ _=>True)Both BsR TxR MsgR Member Field Row H Al Cap(fun _ _=>Logic.I)ltac:(destruct(YeKl s t hp r key value ret Row H Al Cap Q M T K V Run)as[Same|(ns&ord&ht&Ht&Aligned&Moved)];
[now left|right;exists ns,ord,ht;exact(conj Ht(conj Aligned(conj Moved Logic.I)))])M T K V Run)as(stop&target&Next& (Grow&_) &_&_&_&_&Post&Keep).
split;[exact(YdY t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep].
Qed.
Section Marks.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj7G(s t:S)o row r hp key value ret:Pk s ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->YaP s hp r ->Yo s hp ->YivT r hp key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros P Member Field Row H Q M T K V Run Next.
pose proof P as((RM&_) &Own&_).
pose proof(Yj7F s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret)as Any.
cbv zeta in Any.
assert(Pass:history_relocation_step log s t bs tx msg fence first)by(intros X RX;destruct(Any X RM RX Member Field Row H Q M T K V Run)as(A1&_&A2);exact(conj A1(fun b len I _ a Cell=>A2 b len a(or_intror I)Cell))).
split;[|exact Pass].
destruct(Any O RM Own Member Field Row H Q M T K V Run)as(OwnT& (stop&Stop&Grow) &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yj6q O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P Next OwnT _ Dom Byte _ _ _).
- intros k I;exact(Yj6h setter s t _ k I(Yj7E _ k(or_introl eq_refl)I)(proj1 M)Run).
- intros q Hq;unfold Yo in Hq,H;rewrite H in Hq;injection Hq as<-;exists stop;exact(conj Stop Grow).
- intros a L U.
assert(P88:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
apply(Keep _ _ a(or_introl P88));unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a I _ Cell.
destruct Layout as(_&_&_&_&_&_&_&Sub).
exact(Keep b len a(or_intror(Sub b len(or_intror(or_intror I))))Cell).
Qed.
Theorem packet_jset(s t:S)key value ret:mapped s ->Pk s ->Key s key ->(exists tab,Yj s tx 16=Word tab/\Ya s(strlit "t")tab) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K(tab&Field&T)Ky V Run.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
destruct(YDE jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia)J Cap T Ky V(reached_root _ _)Run)as(en&fin&rv&next&count&Seen&Body&End&_&_&_&_&_&_&_&_).
destruct(Yj7B O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t en tab key value ret M P T Ky V Run Seen)as(Pe&Pass&Cells&Te&Ke&Ve).
pose proof(path_mapped _ _ _ _ M Seen)as Me.
assert(Fe:Yj en tx 16=Word tab)by(rewrite Cells by lia;exact Field).
pose proof(YSC bs tx log msg fence first s en key Pass K)as Kk.
destruct(Yj70 O ws item bs pl rows n bo arr tx log buf msg fence first en key Pe Kk)as(h&r&Hr&Slot&RowE&Width&Query).
rewrite Slot in Fe;injection Fe as<-.
pose proof(proj1 Pe)as Tables.
pose proof(proj1 Tables)as(h2&_&_&_&Hp2&Al2&Cap2&_).
unfold Yo in Hr,Hp2;rewrite Hr in Hp2;injection Hp2 as<-.
assert(In16:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
assert(Next:Ybv fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[Query|Query].
- exact(proj1(Yj7D en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv
Tables In16 ltac:(cbn;lia)Slot RowE Hr Al2 Cap2(or_introl Query)Me Te Ke Ve Body)).
- exact(proj1(Ygi3 en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv
Tables In16 ltac:(cbn;lia)Slot RowE Hr Al2 Cap2 Query Me Te Ke Ve Body)). }
destruct(Yj7G en fin transaction_fields _ r h key value rv Pe In16 Slot RowE Hr Query Me Te Ke Ve Body Next)as(Pf&Pass2).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t End Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first Pass(history_relocation_trans log en fin t bs tx msg fence first Pass2(history_relocation_frame log fin t bs tx msg fence first End))).
Qed.
Theorem Yj7H(s t:S)key:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables&_);pose proof Tables as(RM&_).
assert(Tail:YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec)).
{ destruct(Yj6m bs tx msg fence first s key K)as[L|L].
- destruct(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(Q&_).
pose proof(Yj6p O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(Yj6d s t bs pl rows n bo arr tx log builder msg fence first key key RM M Q A Run Ix)as(Ix' &Fl' &Lk' &_).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(YfvC s t bs pl rows n bo arr tx log builder msg fence first key
M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' &Fl' &Lk').
destruct(Yj6y O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as((h&r&H&Slot&Row&_&Query) &_).
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(_&Ts).
destruct(Ylk s t 8 "addr" tx(Yx r)key(proj1 M)Ts Slot A Run)as(en&fin&ret&T&Ky&V&Entry&Body&Exit).
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal(@memaddrs 64 _)Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In8:List.In(Build_record_table 8 20 24 32)tx_rows)by(left;reflexivity).
pose proof(f_equal(@Yy _)Entry)as De.
assert(Se:Yj en tx 8=Word(Yx r)).
{ pose proof(proj2 Slot)as X;change(Yj s tx 8=Word(Yx r))in X;rewrite<-X;exact(f_equal(fun d=>fst d(tx+n2w 8)%w)De). }
assert(He:Yo en h)by(unfold Yo in*;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(Yib s en h r Entry Row)as Re.
assert(RMt:Yao fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(proj1 Tables)as RMs.
exact(proj1(Yj7F en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _ r h key(n2w 1)ret _(proj1(proj1 Pe)) (proj1(proj1 Pe))In8 Se Re He Query Me T Ky V Body)). }
assert(Next:Ybv fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal(@Yy _)Exit)as D.
refine(Yel t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym D)(eq_sym(f_equal(@memaddrs 64 _)Exit))(eq_sym(f_equal(@be 64 _)Exit))_).
split;[exact(Yhg fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(Yj7G en fin transaction_fields _ r h key(n2w 1)ret Pe In8 Se Re He Query Me T Ky V Body Next)as(Pf&Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.
Theorem Yj7I(s t:S)key ret:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(record_read,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables&_);pose proof Tables as(RM&_).
assert(Tail:YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec)).
{ destruct(Yj6m bs tx msg fence first s key K)as[L|L].
- destruct(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(_&Q).
pose proof(Yj6p O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(Yj6e s t bs pl rows n bo arr tx log builder msg fence first key key ret RM M Q A Run Ix)as(Ix' &Fl' &Lk' &_).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(YfvD s t bs pl rows n bo arr tx log builder msg fence first key ret
M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' &Fl' &Lk').
destruct(Yj6y O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as(_& (h&r&H&Slot&Row&_&Query)).
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(Bs&_).
destruct(YoV s t bs(Yx r)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&Ky&V&Body).
assert(Ek:k=key)by(unfold Ya in A,Input;rewrite A in Input;now injection Input).
subst k.
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal(@memaddrs 64 _)Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In72:List.In YaF(owner_rows block_fields))by(apply in_or_app;right;left;reflexivity).
pose proof(f_equal(@Yy _)Entry)as De.
assert(Se:Yj en bs 72=Word(Yx r)).
{ pose proof(proj2 Slot)as X;change(Yj s bs 72=Word(Yx r))in X;rewrite<-X;exact(f_equal(fun d=>fst d(bs+n2w 72)%w)De). }
assert(He:Yo en h)by(unfold Yo in*;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(Yib s en h r Entry Row)as Re.
assert(RMt:Yao fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(proj1(Yj7F en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaF r h key(n2w 1)rv _(proj1(proj1 Pe)) (proj1(proj1 Pe))In72 Se Re He Query Me T Ky V Body)). }
assert(Next:Ybv fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal(@Yy _)Exit)as D.
refine(Yel t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym D)(eq_sym(f_equal(@memaddrs 64 _)Exit))(eq_sym(f_equal(@be 64 _)Exit))_).
split;[exact(Yhg fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(Yj7G en fin block_fields YaF r h key(n2w 1)rv Pe In72 Se Re He Query Me T Ky V Body Next)as(Pf&Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.
End Marks.
End Qcpe.
Module Qcpf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qds Qbu QacN QdN Qah Qao Qa4 Qbg QQ Qab Qaa QacO.
Open Scope N_scope.
Local Opaque evaluate.
Import Qcpb Qdu Qkj Qci.
 
Definition tail_names:=Eval vm_compute in call_closure 5000[](Qci.callees Yb4).
Fixpoint quiet_names(mark:prog 64->bool)(fuel:nat)(names:list funname):list funname:=match fuel with O=>names|S k=>let keep:=List.filter(fun f=>excludes_site mark(fun g=>existsb(fun k=>bool_decide(k=g))names)(bodyof f))names in
if Nat.eqb(List.length keep)(List.length names)then names else quiet_names mark k keep end.
Definition Yj7J(p:prog 64):bool:=match p with Call(Some(_,Some _))_ _=>true|_=>false end.
Definition Yj7K:=Eval vm_compute in quiet_names Yj7J 200 tail_names.
Definition calm f:=existsb(fun k=>bool_decide(k=f))Yj7K.
Definition stopped(r:option(result 64)):Prop:=match r with|None|Some(panSem.Return _)|Some Break|Some Continue=>False|_=>True end.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma Yj7L {F} p(s:state 64 F)q u:Yj7J p=false ->child_run p s q u ->stopped(fst(evaluate(q,u))) ->stopped(fst(evaluate(p,s))).
Proof.
intros Plain Edge Bad;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H, (proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in Bad.
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact Bad.
- destruct(evaluate(p,s))as[[res|]next];[exact Bad|destruct Bad].
- rewrite H;exact Bad.
- rewrite H. cbn[ValWord]. destruct(negb _);exact Bad.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];[|destruct Bad].
destruct kind as[[dst[h|]]|];[discriminate Plain| |];destruct res;try destruct Bad;exact Logic.I.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2. destruct H3 as[->| ->];exact Bad.
- discriminate Plain.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_))as[rr finish];exact Bad.
Qed.
 
 
Lemma Yj7M {F} p(s t:state 64 F)v:evaluate(p,s)=(Some(panSem.Return v),t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
Lemma Yj7N {F} p(s t:state 64 F):evaluate(p,s)=(None,t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
End Qcpf.
Module Qcpg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qds Qbu QacN QdN Qah Qao Qa4 Qbg QQ Qab Qaa QacO.
Open Scope N_scope.
Local Opaque evaluate.
Import Qcpb Qcpf.
 
Section Walk.
Variables(K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool)
(effect nested:funname->list(exp 64)->bool).
Definition free_name x:=negb(existsb(fun k=>bool_decide(k=x))K).
Fixpoint keeps(p:prog 64):bool:=if leaf p then true else match p with|Skip|panLang.Return _|Raise _ _=>true|Assign Local x _=>free_name x|Seq a b|If _ a b=>keeps a&&keeps b|While _ b=>ordinary_with_bytes b&&keeps b|Dec x _ _ b=>free_name x&&keeps b|DecCall x _ f args b=>effect f args&&free_name x&&keeps b|Call(Some(None,None))f args=>effect f args|Call(Some(Some(Local,x),None))f args=>effect f args&&free_name x|_=>false end.
Fixpoint exits(p:prog 64):bool:=if cut p then true else match p with|Skip|panLang.Return _|Raise _ _|Assign _ _ _|Store _ _|Call(Some(_,None))_ _=>true|Seq a b=>exits a&&keeps a&&exits b|If _ a b=>exits a&&exits b|While _ b=>exits b&&ordinary_with_bytes b&&keeps b|Dec x _ _ b=>free_name x&&exits b|DecCall x _ f args b=>effect f args&&free_name x&&exits b|_=>false end.
Fixpoint walk(p:prog 64):bool:=if excludes_site mark allow p then true else if cut p then true else negb(mark p) &&match p with|Dec x _ _ b=>free_name x&&walk b|Seq a b=>walk a&&walk b&&(excludes_site mark allow b||keeps a)
|If _ a b=>walk a&&walk b|While _ b=>walk b&&ordinary_with_bytes b&&keeps b|DecCall x _ f args b=>(allow f||nested f args) &&free_name x&&walk b&&(excludes_site mark allow b||effect f args)
|Call(Some(_,None))f args=>allow f||nested f args|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(L M:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=Yh.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis exit:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->M s ->M t.
Hypothesis seed:forall s,L s ->M s.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis inner:forall p u f args body ls rt v z,nested f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
Hypothesis cut_exits:forall p s v t,cut p=true ->reached root start p s ->L s ->evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->forall q t,reached p s q t ->mark q=true ->Site q t.
Lemma Yj7O p u f args body ls rt v t:reached root start p u ->effect f args=true ->YN p f args ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof. intros A B C D E G;exact(effects p u f args body ls rt v t B C A D E G). Qed.
Lemma Yj7P x k:free_name x=true ->List.In k K ->k<>x.
Proof.
intros Free I ->;unfold free_name in Free;apply Bool.negb_true_iff in Free.
rewrite(proj2(List.existsb_exists _ _)(ex_intro _ x(conj I(proj2(bool_decide_spec _)eq_refl))))in Free;discriminate Free.
Qed.
Lemma Yj7Q x v s:free_name x=true ->L s ->L(set_var x v s).
Proof.
intros Free;refine(same s(set_var x v s)eq_refl eq_refl eq_refl _);intros k I;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Yj7P x k Free I(eq_sym E))|reflexivity].
Qed.
Lemma Yj7R x(s u:state 64 F)saved:free_name x=true ->L u ->L(set_locals(res_var(locals u)(x,saved))u).
Proof.
intros Free;refine(same u(set_locals(res_var(locals u)(x,saved))u)eq_refl eq_refl eq_refl _);intros k I;cbn[set_locals locals].
rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[|reflexivity].
first[contradiction(Yj7P x k Free I E)|contradiction(Yj7P x k Free I(eq_sym E))].
Qed.
Lemma Yj7S p:keeps p=true ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Proof.
induction p;intros Check st fin At Init Run;cbn[keeps]in Check;match type of Check with context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Leaf end;try exact(leaves _ st fin Leaf At Init Run);try discriminate Check.
all:try solve[rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Init].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free&Body).
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply(Yj7R m st);[exact Free|].
refine(IHp Body _ u(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ Read(proj1(bool_decide_spec _)Shape))) (Yj7Q m val st Free Init)B).
- destruct v;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);[|discriminate Run].
injection Run as<-;exact(Yj7Q m _ st Check Init).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U;[discriminate Run|].
exact(IHp2 B u fin(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U))
(IHp1 A st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin Next Init Run)|exact(IHp2 B st fin Next Init Run)].
- apply andb_true_iff in Check as(Ord&Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Init].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(YfT p Ord _ _ _ B)as Flow.
destruct res as[res|];[destruct res;try discriminate Run;contradiction Flow|].
assert(Lu:L u)by exact(IHp Body _ u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))
(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)B).
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))Lu Run).
- destruct o as[[[[[|]x]|][handler|]]|];try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run];destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
+apply andb_true_iff in Check as(Eff&Free).
destruct(is_valid_value _ _ _ _);[|discriminate Run];injection Run as<-.
cbn[set_kvar];apply(Yj7Q x _ _ Free).
exact(Yj7O _ st m l body ls rt v u At Eff(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
+injection Run as<-.
exact(Yj7O _ st m l body ls rt v u At Check(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff&Free) &Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply(Yj7R m st);[exact Free|].
refine(IHp Body _ w(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(Yj7Q m v _ Free(Yj7O _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B))C).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
Qed.
Lemma Yj7T u l:M u ->M(set_locals l u).
Proof. exact(exit u(set_locals l u)eq_refl eq_refl eq_refl). Qed.
Lemma exits_sound p:exits p=true ->forall s t v,reached root start p s ->L s ->evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Proof.
induction p;intros Check st fin val At Init Run;cbn[exits]in Check;match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_exits _ st val fin Stop At Init Run);try discriminate Check.
- rewrite evaluate_eqn in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free&Body).
destruct(eval st e)as[w|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m w st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply Yj7T;refine((IHp Body _ u val(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ Read(proj1(bool_decide_spec _)Shape))) (Yj7Q m w st Free Init)B)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|],(eval st e0);try discriminate Run;destruct(mem_stores _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((A&Ka) &B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection Run as -> ->;exact(IHp1 A st fin val(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U).
+exact(IHp2 B u fin val(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U))
(Yj7S p1 Ka st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin val Next Init Run)|exact(IHp2 B st fin val Next Init Run)].
- repeat rewrite andb_true_iff in Check;destruct Check as((Ex&Ord) &Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|discriminate Run].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(YfT p Ord _ _ _ B)as Flow.
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))as Inside.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
destruct res as[res|].
{ destruct res;try discriminate Run;contradiction Flow. }
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))(Yj7S p Body _ u Inside Here B)Run).
- destruct o as[[dst[handler|]]|];try discriminate Check.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|];[|discriminate Run];destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u];destruct res as[res|];[|discriminate Run];destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
destruct dst as[[kind x]|];[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff&Free) &Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply Yj7T;refine((IHp Body _ w val(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(Yj7Q m v _ Free(Yj7O _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B))C)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(FLOOKUP _ _),(eval st e);try discriminate Run;destruct(_&&_)%bool;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(_<=?_);[|discriminate Run];injection Run as _<-.
exact(exit st(empty_locals st)eq_refl eq_refl eq_refl(seed st Init)).
Qed.
Lemma Yj7U p(u:state 64 F)f args body ls rt:Yj7J p=false ->~stopped(fst(evaluate(p,u))) ->YN p f args ->QJ.entry_call u f args body ls rt ->exists v z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z).
Proof.
intros Plain Good Here Enter.
assert(Edge:child_run p u body(set_locals ls(dec_clock u))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Calm:~stopped(fst(evaluate(body,set_locals ls(dec_clock u)))))by(intro B;exact(Good(Yj7L _ _ _ _ Plain Edge B))).
assert(Alive:~broken(fst(evaluate(p,u)))).
{ intro B;apply Good;destruct B as[->| ->];exact Logic.I. }
destruct(Yj75 p u p u f args body ls rt Alive(reached_root _ _)Here Enter)as(r&t&Run&Kind).
rewrite Run in Calm|-*;destruct Kind as[(v& ->)|[(tag&v& ->)|(e& ->)]];
[exists v,t;reflexivity|exfalso;exact(Calm Logic.I)|exfalso;exact(Calm Logic.I)].
Qed.
Theorem Yj7V p:walk p=true ->forall s q t,reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->reached p s q t ->mark q=true ->Site q t.
Proof.
assert(Next:forall p(s:state 64 F)x u,~stopped(fst(evaluate(p,s))) ->Yj7J p=false ->child_run p s x u ->~stopped(fst(evaluate(x,u)))).
{ intros p0 s0 x u Good Plain Edge B;exact(Good(Yj7L _ _ _ _ Plain Edge B)). }
induction p;intros Check st site fin Root Good Init At Mark;cbn[walk]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Root)Safe At);congruence];match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_sites _ st Stop Root Good Init site fin At Mark);apply andb_true_iff in Check as(Off&Check);apply Bool.negb_true_iff in Off;try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(YP _ _ coded _ _ Root)as Cs;repeat rewrite andb_true_iff in Check.
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
inversion Edge;subst;destruct Check as(Free&Body).
exact(IHp Body _ _ _ Path Live(Yj7Q m val st Free Init)Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as((A&B) &Prefix);inversion Edge;subst.
+exact(IHp1 A _ _ _ Path Live Init Tail Mark).
+apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path Live(Yj7S p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as(A&B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;
[exact(IHp1 A _ _ _ Path Live Init Tail Mark)|exact(IHp2 B _ _ _ Path Live Init Tail Mark)].
- destruct Check as((Body&Ord) &Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Good Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Root Good Init At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+exact(IHp Body _ _ _ Path Live Here Tail Mark).
+match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_|- _=>pose proof(YfT p Ord _ _ _ B)as Flow;pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;destruct R as[->| ->];[|contradiction Flow];refine(IH(clock u)ltac:(lia)u eq_refl Path Live(Yj7S p Keep _ u _ Here B)Tail);eapply reached_child;[exact Root|eapply while_body_run;eassumption]end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply orb_true_iff in Check as[Out|In];
[pose proof(Yer mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence|destruct(Yj7U _ st _ _ _ _ _(eq_refl:Yj7J(Call(Some(dst,None))m l)=false)Good(conj eq_refl eq_refl)E)as(v&z&Run);exact(inner(Call(Some(dst,None))m l)st _ _ _ _ _ v z In(conj eq_refl eq_refl)Root Init E Run site fin Tail Mark)]end.
- destruct Check as(((Allowed&Free) &Rest) &Effect);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply orb_true_iff in Allowed as[Out|In];
[pose proof(Yer mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence|destruct(Yj7U(DecCall m s m0 l p)st _ _ _ _ _ eq_refl Good(conj eq_refl eq_refl)E)as(v&z&Run);exact(inner(DecCall m s m0 l p)st _ _ _ _ _ v z In(conj eq_refl eq_refl)Root Init E Run site fin Tail Mark)]end.
+pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>refine(IHp Rest _ _ _ Path Live(Yj7Q m w _ Free(Yj7O _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);split;reflexivity end.
Qed.
End Walk.
End Qcpg.
Module Qcph.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qiw Qci Qax Qbj Qbe Qeb QbLi.
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation deleter:=(Yi guestFn_htab_del).
 
Definition Yj7W(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global h;_]);_]_)=>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(h=strlit "ts")
|_=>false end.
Definition site_mark p:=YFT p||Yj76 p||Yj7W p.
Definition Yj7X:=Eval vm_compute in quiet_names site_mark 200 tail_names.
Definition plain f:=existsb(fun k=>bool_decide(k=f))Yj7X.
Definition Yj7Y(p:prog 64):prog 64:=match p with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example site_mark_checks:forallb(YaG site_mark plain)(functions guestAst)=true/\
site_mark setter=true/\site_mark deleter=true/\site_mark query=true/\
excludes_site site_mark plain(Yj7Y setter)=true/\excludes_site site_mark plain(Yj7Y deleter)=true/\
Yj7W setter=false/\Yj7W deleter=false/\Yj76 setter=false/\YFT deleter=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y3b {F}(u:state 64 F)f args body ls rt ps b0 rt0:code u=Yh ->QJ.entry_call u f args body ls rt ->FLOOKUP Yh f=Some(ps,(b0,rt0)) ->body=b0/\exists vs,extra.OPT_MMAP(eval u)args=Some vs/\ls=FUPDATE_LIST FEMPTY(Galette.HOL.src.list.src.list.ZIP(List.map fst ps,vs)).
Proof.
intros C(vs&Args&Look&_)Fn;unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- _.
split;[reflexivity|exists vs;exact(conj Args eq_refl)].
Qed.
 
Lemma Yj7Z {F}(en:state 64 F)p q t:code en=Yh ->p=setter \/p=deleter ->reached p en q t ->site_mark q=true ->q=p/\t=en.
Proof.
intros C Kind At Mark;destruct site_mark_checks as(Closed&_&_&_&Below1&Below2&_).
destruct(Ya2 _ _ _ _ At)as[(-> & ->)|(x&u&Edge&Tail)];[auto|exfalso].
assert(Off:excludes_site site_mark plain x=true)by(destruct Kind as[->| ->];inversion Edge;subst;assumption).
pose proof(YaU site_mark plain Closed _ _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Off Tail).
congruence.
Qed.
Section Bodies.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Definition good(q:prog 64)(t:S):Prop:=
(q=query ->Pk t/\exists key,Key t key/\Ya t(strlit "addr")key) /\
(q=setter ->Pk t/\set_operands bs tx msg t) /\(q=deleter ->Pk t/\Yj6x tx t).
Definition rule(body:prog 64)(en:S):Prop:=forall v z,evaluate(body,en)=(Some(panSem.Return v),z) ->
(forall q t,reached body en q t ->site_mark q=true ->good q t) /\Pk z/\keep en z.
Lemma Yj7a(t:S):Pk t ->set_operands bs tx msg t ->good setter t.
Proof.
intros P Q;destruct site_mark_checks as(_&Ms&Md&Mq&_&_&N1&N2&N3&N4).
split;[intro E;apply(f_equal Yj7W)in E;rewrite N1 in E;vm_compute in E;discriminate E|].
split;[intros _;exact(conj P Q)|intro E;apply(f_equal Yj76)in E;rewrite N3 in E;vm_compute in E;discriminate E].
Qed.
Lemma Yj7b(t:S):Pk t ->Yj6x tx t ->good deleter t.
Proof.
intros P Q;destruct site_mark_checks as(_&Ms&Md&Mq&_&_&N1&N2&N3&N4).
split;[intro E;apply(f_equal Yj7W)in E;rewrite N2 in E;vm_compute in E;discriminate E|].
split;[intro E;apply(f_equal YFT)in E;rewrite N4 in E;vm_compute in E;discriminate E|intros _;exact(conj P Q)].
Qed.
Lemma Yj7c(t:S)key:Pk t ->Key t key ->Ya t(strlit "addr")key ->good query t.
Proof.
intros P K A.
split;[intros _;exact(conj P(ex_intro _ key(conj K A)))|].
split;intro E;[apply(f_equal YFT)in E|apply(f_equal Yj76)in E];vm_compute in E;discriminate E.
Qed.
Lemma Yj7d(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->keep s t.
Proof. exact(history_relocation_data log s t bs tx msg fence first). Qed.
Lemma Yj7e(s u t:S):keep s u ->keep u t ->keep s t.
Proof. exact(history_relocation_trans log s u t bs tx msg fence first). Qed.
Theorem setter_sites(en:S):code en=Yh ->Pk en ->set_operands bs tx msg en ->forall q t,reached setter en q t ->site_mark q=true ->good q t.
Proof. intros C P Q q t At Mark;destruct(Yj7Z en setter q t C(or_introl eq_refl)At Mark)as(-> & ->);exact(Yj7a en P Q). Qed.
 
Definition Yj7f name(f:funname)(args:list(exp 64)):=bool_decide(f=name).
Example journal_walks:walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(Yj7f(strlit "htab_set"))jset=true/\
walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(Yj7f(strlit "htab_del"))jdel=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yj7g(en:S)body name target ps rt0:mapped en ->walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(Yj7f name)body=true ->FLOOKUP Yh name=Some(ps,(target,rt0)) ->target=setter \/target=deleter ->
(exists v z,evaluate(body,en)=(Some(panSem.Return v),z)) ->forall q t,reached body en q t ->site_mark q=true ->q=target/\reached body en target t.
Proof.
intros M Walk Fn Kind(v&z&Run)q t At Mark.
refine(Yj7V[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(Yj7f name)body en(fun _=>True)
(fun q t=>q=target/\reached body en target t)(proj1 M)(proj1 site_mark_checks)(fun _ _ _ _ _ _ _=>Logic.I)
(fun _ _ _ _ _ _ _=>Logic.I)ltac:(intros;exact Logic.I)_ _
body Walk en q t(reached_root _ _)(Yj7M _ _ _ _ Run)Logic.I At Mark).
- intros p u f args b ls rt w y Name Here Visit _ Enter _ q0 t0 Inside Mark0.
apply bool_decide_spec in Name;subst f.
destruct(Y3b u name args b ls rt ps target rt0(YP _ _(proj1 M)_ _ Visit)Enter Fn)as(-> &_).
assert(Edge:reached body en target(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(Yj7Z _ target q0 t0(YP _ _(proj1 M)_ _ Edge)Kind Inside Mark0)as(-> & ->).
exact(conj eq_refl Edge).
- intros;discriminate.
Qed.
Theorem Yj7h(en:S)key value:mapped en ->Pk en ->Key en key ->
(exists tab,Yj en tx 16=Word tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->rule jset en.
Proof.
intros M P K(tab&Field&T)Ky V v z Run.
split;[|exact(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z key value v M P K(ex_intro _ tab(conj Field T))Ky V Run)].
intros q t At Mark.
destruct(Yj7g en jset(strlit "htab_set")setter _ _ M(proj1 journal_walks)
(ltac:(vm_compute;reflexivity):FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))
(or_introl eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> &Seen).
destruct(Yj7B O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key value v M P T Ky V Run Seen)as(Pt&Pass&Cells&Tt&Kt&Vt).
apply(Yj7a t Pt).
refine(Yj71 O ws item bs pl rows n bo arr tx log buf msg fence first t key value tab Pt(YSC bs tx log msg fence first en t key Pass K)_ Tt Kt Vt).
rewrite Cells by lia;exact Field.
Qed.
Theorem Yj7i(en z:S)key tab v:mapped en ->Pk en ->Yj en tx 32=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(jdel,en)=(Some(panSem.Return v),z) ->forall q t,reached jdel en q t ->site_mark q=true ->good q t.
Proof.
intros M P Field T Ky Run q t At Mark.
destruct(Yj7g en jdel(strlit "htab_del")deleter _ _ M(proj2 journal_walks)
(ltac:(vm_compute;reflexivity):FLOOKUP Yh(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One)))
(or_intror eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> &Seen).
destruct(Yj7C O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key v M P T Ky Run Seen)as(Pt&_&Cells&Tt).
apply(Yj7b t Pt);exists tab;split;[rewrite Cells by lia;exact Field|exact Tt].
Qed.
 
Local Abbreviation addr_name:=[strlit "addr"].
Section Rule.
Variables(en:S)(key:word 64)(body:prog 64)(leaf cut:prog 64->bool)(nested:funname->list(exp 64)->bool)(fresh:funname->bool).
Definition inv(s:S):=Pk s/\keep en s/\Ya s(strlit "addr")key.
Definition YXB f args:=nested f args||arithmetic_reader 10 f||fresh f.
Theorem Yj7j:mapped en ->Pk en ->Ya en(strlit "addr")key ->walk addr_name site_mark plain leaf cut YXB nested body=true ->exits addr_name leaf cut YXB body=true ->
(forall p s t,leaf p=true ->reached body en p s ->inv s ->evaluate(p,s)=(None,t) ->inv t) ->
(forall p u f args b ls rt v t,fresh f=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->Pk t/\keep u t) ->
(forall p u f args b ls rt,nested f args=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->rule b(set_locals ls(dec_clock u))) ->
(forall p s v t,cut p=true ->reached body en p s ->inv s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Pk t/\keep s t) ->
(forall p s,cut p=true ->reached body en p s ->~stopped(fst(evaluate(p,s))) ->inv s ->forall q t,reached p s q t ->site_mark q=true ->good q t) ->rule body en.
Proof.
intros M P A Walk Exits Leaves Fresh Nested CutExit CutSite v z Run.
assert(Same:forall s t:S,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k addr_name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->inv s ->inv t).
{ intros s t D Dm B Loc(Ps&Ks&As).
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(Yj7e en s t Ks(Yj7d s t D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
assert(Exit:forall s t:S,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Pk s/\keep en s ->Pk t/\keep en t).
{ intros s t D Dm B(Ps&Ks).
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|exact(Yj7e en s t Ks(Yj7d s t D Dm B))]. }
assert(Back:forall(u t:S),inv u ->Pk t ->keep u t ->inv(set_locals(locals u)t)).
{ intros u t(Pu&Ku&Au)Pt Kt.
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first t(set_locals(locals u)t)eq_refl eq_refl eq_refl Pt)|].
split;[exact(Yj7e en t(set_locals(locals u)t)(Yj7e en u t Ku Kt)(Yj7d t(set_locals(locals u)t)eq_refl eq_refl eq_refl))|exact Au]. }
assert(Effects:forall p u f args b ls rt w t,YXB f args=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),t) ->inv(set_locals(locals u)t)).
{ intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold YXB in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N|R]|F0].
- destruct(Nested p u f args b ls rt N Here At Iu Enter w t Ev)as(_&Pt&Kt).
exact(Back u t Iu Pt(Yj7e u(set_locals ls(dec_clock u))t(Yj7d u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)Kt)).
- pose proof Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as Cu.
pose proof(YbV 10 f R vs b ls rt ltac:(rewrite<-Cu;exact Look)_ _ _(Cu:code(set_locals ls(dec_clock u))=Yh)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- destruct(Fresh p u f args b ls rt w t F0 Here At Iu Enter Ev)as(Pt&Kt);exact(Back u t Iu Pt Kt). }
assert(Init:inv en)by exact(conj P(conj(Yj7d en en eq_refl eq_refl eq_refl)A)).
split.
- intros q0 t0;refine(Yj7V addr_name site_mark plain leaf cut YXB nested body en inv good(proj1 M)(proj1 site_mark_checks)Same Leaves Effects _ CutSite body Walk en q0 t0(reached_root _ _)(Yj7M _ _ _ _ Run)Init).
intros p u f args b ls rt w y N Here At Iu Enter Ev.
exact(proj1(Nested p u f args b ls rt N Here At Iu Enter w y Ev)).
- refine(exits_sound addr_name leaf cut YXB body en inv(fun s=>Pk s/\keep en s)Same Exit(fun s I=>conj(proj1 I)(proj1(proj2 I)))Leaves Effects _ body Exits en z v(reached_root _ _)Init Run).
intros p s w t C At Is Ev;destruct(CutExit p s w t C At Is Ev)as(Pt&Kt).
exact(conj Pt(Yj7e en s t(proj1(proj2 Is))Kt)).
Qed.
End Rule.
End Bodies.
End Qcph.
Module Qcpi.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qc6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qiw Qci Qax Qbj Qbe Qeb QbLi QtW.
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation set_account:=(Yi guestFn_set_account).
Local Abbreviation destroy_account:=(Yi guestFn_destroy_account).
Ltac entry_values C Enter Fn:=let vs:=fresh "vs" in let Args:=fresh "Args" in let Look:=fresh "Look" in let T:=fresh "Shapes" in
destruct Enter as(vs&Args&Look&_);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:T in Look;[|discriminate Look];injection Look as<- <- _;apply andb_true_iff in T as(_&T);apply bool_decide_spec in T;split;[reflexivity|];cbn[extra.OPT_MMAP]in Args;repeat match type of Args with context[eval ?u ?e]=>destruct(eval u e)eqn:?;[|discriminate Args]end;cbn in Args;injection Args as<-;repeat match goal with H:Galette.HOL.src.list.src.list.LIST_REL _(_::_) (_::_) |- _=>inversion H;subst;clear H end;repeat match goal with H:?P|- _=>let Q:=eval cbn in P in lazymatch Q with One=shape_of ?v=>let N:=fresh in pose proof(eq_sym(H:One=shape_of v))as N;clear H;destruct(YeVI v N)as([?w] & ->);clear N end end.
Lemma Yj7k {F}(u:state 64 F)f e b ls rt x b0 rt0:code u=Yh ->FLOOKUP Yh f=Some([(x,One)],(b0,rt0)) ->QJ.entry_call u f[e]b ls rt ->b=b0/\exists w,eval u e=Some(ValWord w) /\ls=FEMPTY|+(x,ValWord w).
Proof. intros C Fn Enter;entry_values C Enter Fn;eexists;repeat split;reflexivity. Qed.
Lemma Yj7l {F}(u:state 64 F)f e1 e2 b ls rt x y b0 rt0:code u=Yh ->FLOOKUP Yh f=Some([(x,One);(y,One)],(b0,rt0)) ->QJ.entry_call u f[e1;e2]b ls rt ->b=b0/\exists w1 w2,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 2 eexists;repeat split;reflexivity. Qed.
Lemma Yj7m {F}(u:state 64 F)f e1 e2 e3 b ls rt x y z b0 rt0:code u=Yh ->FLOOKUP Yh f=Some([(x,One);(y,One);(z,One)],(b0,rt0)) ->QJ.entry_call u f[e1;e2;e3]b ls rt ->b=b0/\exists w1 w2 w3,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\eval u e3=Some(ValWord w3) /\
ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2)|+(z,ValWord w3).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 3 eexists;repeat split;reflexivity. Qed.
Example account_decls:FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_account,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)) /\
FLOOKUP Yh(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_account,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yj7n(args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "addr")|_=>false end.
Definition YCZ(p:prog 64):=false.
Definition Y1Q(f:funname):=false.
Definition set_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "jset") &&match args with[panLang.Load One(Op asm.Add[Var Global g;panLang.Const off]);Var Local k;Var Local v]=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)&&bool_decide(k=strlit "addr")&&bool_decide(v=strlit "a")
|_=>false end.
Definition Yj7o(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&Yj7n args&&Nat.eqb(List.length args)1||bool_decide(f=strlit "set_account")&&Yj7n args&&Nat.eqb(List.length args)2.
Definition Yj7p(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&Yj7n args&&Nat.eqb(List.length args)1||bool_decide(f=strlit "set_account")&&Yj7n args&&Nat.eqb(List.length args)2.
Example account_walks:let ok:=fun nested p=>walk[strlit "addr"]site_mark plain YCZ YCZ(YXB nested Y1Q)nested p&&exits[strlit "addr"]YCZ YCZ(YXB nested Y1Q)p in
ok set_call set_account=true/\ok Yj7o destroy_account=true/\ok Yj7p commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yj7q {F}(u:state 64 F)f args b ls rt b0 key(ps:list(mlstring*shape)):code u=Yh ->FLOOKUP Yh f=Some(ps,(b0,One)) ->
(ps=[(strlit "addr",One)] /\List.length args=1%nat \/exists y,ps=[(strlit "addr",One);(y,One)] /\y<>strlit "addr" /\List.length args=2%nat) ->Yj7n args=true ->Ya u(strlit "addr")key ->QJ.entry_call u f args b ls rt ->b=b0/\Ya(set_locals ls(dec_clock u))(strlit "addr")key/\
forall y e,ps=[(strlit "addr",One);(y,One)] ->y<>strlit "addr" ->args=[Var Local(strlit "addr");e] ->exists w,eval u e=Some(ValWord w) /\Ya(set_locals ls(dec_clock u))y w.
Proof.
intros C Fn Shape First A Enter.
destruct args as[|e args];[discriminate First|].
destruct e;try discriminate First;destruct v;try discriminate First.
cbn[Yj7n]in First;apply bool_decide_spec in First;subst m.
destruct Shape as[(-> &Len)|(y& -> &Ny&Len)].
- destruct args as[|e2 args];[|discriminate Len].
destruct(Yj7k u f _ b ls rt _ _ _ C Fn Enter)as(-> &w&Ev& ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold Ya in A;rewrite A in Ev;injection Ev as<-.
split;[reflexivity|split;[|intros;discriminate]].
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct args as[|e2[|e3 args]];try discriminate Len.
destruct(Yj7l u f _ e2 b ls rt _ _ _ _ C Fn Enter)as(-> &w&w2&Ev&Ev2& ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold Ya in A;rewrite A in Ev;injection Ev as<-.
split;[reflexivity|split].
+unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
+intros y0 e E _ E2;injection E as<-;injection E2 as<-;exists w2;split;[exact Ev2|].
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Section Accounts.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj7r en key(s:S):Key en key ->inv O ws item bs pl rows n bo arr tx log buf msg fence first en key s ->Key s key.
Proof. intros K(_&Pass&_);exact(YSC bs tx log msg fence first en s key Pass K). Qed.
Lemma Y9P(u:S)ls:Pk u ->Pk(set_locals ls(dec_clock u)).
Proof. exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl). Qed.
Lemma Yj7s(u:S)ls key:Key u key ->Key(set_locals ls(dec_clock u))key.
Proof. exact(YSC bs tx log msg fence first u(set_locals ls(dec_clock u))key(Yj7d bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma Yj7t(u:S)ls:mapped u ->mapped(set_locals ls(dec_clock u)).
Proof. exact(fun M=>M). Qed.
Theorem Yj7u(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule set_account en.
Proof.
intros M P K A.
refine(Yj7j O ws item bs pl rows n bo arr tx log buf msg fence first en key set_account YCZ YCZ set_call Y1Q M P A(proj1(andb_prop _ _(proj1 account_walks)))(proj2(andb_prop _ _(proj1 account_walks)))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold set_call in Name;apply andb_true_iff in Name as(F0&Args);apply bool_decide_spec in F0;subst f.
repeat match type of Args with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate Args end.
repeat rewrite andb_true_iff in Args;destruct Args as(((G&Off) &Ka) &Va);apply bool_decide_spec in G,Off,Ka,Va;subst.
destruct(Yj7m u _ _ _ _ b ls rt _ _ _ _ _(proj1 Mu)(proj1 account_decls)Enter)as(-> &t&k&a&Et&Ek&Ea& ->).
pose proof(proj1 Iu)as Pu.
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first u Pu)as(_&Ts).
destruct(YcNg u(strlit "ts")16 _ Et)as(h&tab&Gh&_&Cell&Eq).
rewrite Ts in Gh;injection Gh as<-;injection Eq as ->.
pose proof(proj2(proj2 Iu))as Au;change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord k))in Ek.
unfold Ya in Au;rewrite Au in Ek;injection Ek as<-.
refine(Yj7h O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key a(Yj7t u _ Mu)(Y9P u _ Pu)
(Yj7s u _ key(Yj7r en key u K Iu))(ex_intro _ tab(conj Cell _))_ _).
all:unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Accounts.
End Qcpi.
Module Qcpj.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA QsL Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qiw Qci Qax Qbj Qbe Qeb QbLi Q4A Qb09 QSL QccF QbLf.
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation sk_make:=(Yi guestFn_sk_make).
Local Abbreviation set_account:=(Yi guestFn_set_account).
Local Abbreviation destroy_account:=(Yi guestFn_destroy_account).
Definition storage_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "jdel").
Definition Yj7v(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "htab_set")then true else if bool_decide(f=strlit "sk_make")then true else arithmetic_reader 10 f.
Example storage_walk:walk[]site_mark plain YCZ YCZ Yj7v storage_call clear_storage=true/\
forallb(fun k=>keeps_key k Ydm setter&&keeps_key k Ydm sk_make)YTW=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_decls:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(jdel,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Destroy.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Definition Yj7w(en:S)low(s:S):=
(forall k,List.In k YTW ->FLOOKUP(globals s)k=FLOOKUP(globals en)k) /\YaJ low(globals s).
Lemma Yj7x(en u:S)site f args hp:mapped en ->Pk en ->Yo en hp ->Yj7w en(w2n hp)u ->reached clear_storage en site u ->YN site f args ->storage_clear_summarized_call f=true ->Pk u/\(forall off,off+8<=72 ->Yj u tx off=Yj en tx off).
Proof.
intros M P Hp(Names& (top&Top&Grow&_))At Here Kind.
pose proof P as((RM&Ix&Fl&Lk) &Own& (J&Cap&Sk) &_).
pose proof Layout as(Order&_&Before&After&_).
destruct(YgzP en u site f args bs pl rows n bo arr tx log builder msg fence first
M RM Ix Fl Order Sk Lk At Here Kind)as(RM' &Ix' &Fl' &Lk' &Cells&_&Early).
destruct(history_clear_prefix_effects en u site f args bs pl rows n bo arr tx log builder msg fence first
M RM Ix Fl Order Sk Lk At Here Kind)as(_&Step).
split;[|exact Cells].
refine(Yj6q O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P(conj RM'(conj Ix'(conj Fl' Lk'))) (proj1(Step O Own))Names _(reached_byte_order _ _ _ _ At)_ _(Yj6t O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P Step)).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
- intros q Hq;unfold Yo in Hq,Hp;rewrite Hp in Hq;injection Hq as<-;exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.
Theorem Yj7y(en:S):mapped en ->Pk en ->Rule clear_storage en.
Proof.
intros M P v z Run.
split;[|exact(Yj6v O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z v M P Run)].
pose proof P as(_&_& (_&_&Sk) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as((Lo&Hi) &_).
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first en P)as(_&Ts).
intros q t;refine(Yj7V[]site_mark plain YCZ YCZ Yj7v storage_call clear_storage en(Yj7w en(w2n hp))
(good O ws item bs pl rows n bo arr tx log buf msg fence first)(proj1 M)(proj1 site_mark_checks)_ _ _ _ _ clear_storage(proj1 storage_walk)en q t(reached_root _ _)(Yj7M _ _ _ _ Run)_).
- intros s u D _ _ _(Names&Heap);pose proof(f_equal snd D:globals u=globals s)as G.
split;rewrite G;[exact Names|exact Heap].
- intros;discriminate.
- intros p u f args b ls rt w y Eff Here At(Names&Heap)Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Body:Yy y=Yy u \/((b=setter \/b=sk_make) /\evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),y))).
{ unfold Yj7v in Eff.
assert(Cases:arithmetic_reader 10 f=true \/f=strlit "htab_set" \/f=strlit "sk_make").
{ destruct(bool_decide(f=strlit "htab_set"))eqn:F1;[apply bool_decide_spec in F1;auto|];destruct(bool_decide(f=strlit "sk_make"))eqn:F2;[apply bool_decide_spec in F2;auto|left;exact Eff]. }
destruct Cases as[R|[->| ->]].
- left;pose proof Enter as(vs&_&Look&_).
exact(YbV 10 f R vs b ls rt ltac:(rewrite<-(proj1 Mu);exact Look)_ _ _(proj1 Mu:code(set_locals ls(dec_clock u))=Yh)Ev).
- right;split;[left;exact(proj1(Y3b u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))|exact Ev].
- right;split;[right;exact(proj1(Y3b u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 storage_decls))))|exact Ev]. }
change(Yj7w en(w2n hp)y).
destruct Body as[D|(Kind&Ev')].
+pose proof(f_equal snd D:globals y=globals u)as G;split;rewrite G;[exact Names|exact Heap].
+pose proof(proj2 storage_walk)as All;rewrite List.forallb_forall in All.
split.
*intros k I;rewrite<-(Names k I);pose proof(All k I)as A;apply andb_true_iff in A as(A1&A2).
refine(Yj6h b(set_locals ls(dec_clock u))y _ k I _(proj1 Mu)Ev').
destruct Kind as[->| ->];assumption.
*destruct Kind as[->| ->];[exact(Yhw setter(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')|exact(Yhw sk_make(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')].
- intros p u f args b ls rt w y Name Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:reached clear_storage en b(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Kind:storage_clear_summarized_call f=true).
{ unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(Yj7x en u p f args hp M P Hp Iu At Here Kind)as(Pu&Cells).
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first _ Pe)as(_&Te).
unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
+pose proof(proj1(Y3b u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))as ->.
destruct(Y07 en _ tx(proj1 M)Edge Te)as(tab&key&_&Field&T&Ky&V).
pose proof(reached_mark_key en _(YE bs)(proj1 M)Sk ltac:(pose proof(w2n_lt tx);lia)Edge)as Ky2.
exact(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first(set_locals ls(dec_clock u))(proj1 Mu)Pe(Yj72 O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ _ tab Pe Field T Ky2 V)).
+pose proof(proj1(Y3b u _ args b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 storage_decls))))as ->.
destruct(YXD en _ tx(proj1 M)Edge Ts)as(tab&key&_&Field&T&Ky).
refine(Yj7i O ws item bs pl rows n bo arr tx log buf msg fence first Layout(set_locals ls(dec_clock u))y key tab w(Yj7t u ls Mu)Pe _ T Ky Ev).
rewrite<-Field;exact(Cells 32 ltac:(lia)).
- intros;discriminate.
- split;[intros;reflexivity|exists hp;exact(conj Hp(conj(N.le_refl _)Lim))].
Qed.
Lemma account_operand(en u:S)key f args b ls rt b0(N:nat):Yj7n args=true ->Nat.eqb(List.length args)N=true ->FLOOKUP Yh f=Some(match N with 1%nat=>[(strlit "addr",One)]|_=>[(strlit "addr",One);(strlit "a",One)]end,(b0,One)) ->N=1%nat \/N=2%nat ->mapped u ->Key en key ->inv O ws item bs pl rows n bo arr tx log buf msg fence first en key u ->QJ.entry_call u f args b ls rt ->b=b0/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key/\
Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros First Len Fn Two Mu K Iu Enter;apply Nat.eqb_eq in Len.
destruct(Yj7q u f args b ls rt b0 key _(proj1 Mu)Fn
ltac:(destruct Two as[->| ->];[left;split;[reflexivity|exact Len]|right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|exact Len]]])First(proj2(proj2 Iu))Enter)as(-> &A&_).
split;[reflexivity|split;[exact(Yj7t u ls Mu)|split;[exact(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))|split;[|exact A]]]].
exact(Yj7s bs tx log msg fence first u ls key(Yj7r O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)).
Qed.
Theorem Yj7z(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule destroy_account en.
Proof.
intros M P K A.
refine(Yj7j O ws item bs pl rows n bo arr tx log buf msg fence first en key destroy_account YCZ YCZ Yj7o Y1Q M P A(proj1(andb_prop _ _(proj1(proj2 account_walks))))(proj2(andb_prop _ _(proj1(proj2 account_walks))))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj7o in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(Yj7y _ Me Pe).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7u O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.
Theorem commit_rule(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule commit en.
Proof.
intros M P K A.
refine(Yj7j O ws item bs pl rows n bo arr tx log buf msg fence first en key commit YCZ YCZ Yj7p Y1Q M P A(proj1(andb_prop _ _(proj2(proj2 account_walks))))(proj2(andb_prop _ _(proj2(proj2 account_walks))))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj7p in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7z _ key Me Pe Ke Ae).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7u O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.
End Destroy.
End Qcpj.
Module Qcpk.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qiw Qci Qax Qbj Qbe.
Section Phase.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj80(w:S)l:Pk w ->Pk(set_locals l w).
Proof. exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first w(set_locals l w)eq_refl eq_refl eq_refl). Qed.
Lemma Yj81(s w:S)l:keep s w ->keep s(set_locals l w).
Proof. intro K;exact(Yj7e bs tx log msg fence first s w(set_locals l w)K(Yj7d bs tx log msg fence first w(set_locals l w)eq_refl eq_refl eq_refl)). Qed.
 
Definition phase(p:prog 64)(s:S):Prop:=
(~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\
(forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z/\keep s z).
Section Tail.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(s:S)(L:S->Prop).
End Tail.
 
Lemma Yj82(s t:S)hp top:Pk s ->table_heap_frame s t hp top ->
(forall k,List.In k YTW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pk t/\keep s t.
Proof.
intros P H Names;split;[exact(Yj6r O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names)|].
intros X RX;split;[exact(proj1(Yxy s t bs tx msg fence first hp top H X RX))|].
intros b len I _ p W;apply(table_older_words _ _ _ _ H).
destruct RX as(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym(table_heap_before _ _ _ _ H))Hq)as E;injection E as<-.
destruct(Fit b len I)as(_&_&End);unfold YB in W;lia.
Qed.
End Phase.
End Qcpk.
Module Qcpl.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qiw Qci Qax Qbj Qbe Qeb Qgg Qc6 Qbd Qb21 Qqq QfZ.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation record_read:=(Yi guestFn_record_pre_state_read).
Local Abbreviation prestate:=(Yi guestFn_get_pre_state_account_optional).
Local Abbreviation get_account:=(Yi guestFn_get_account).
Definition Yj83(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set")&&YcNa Ysw args|_=>false end.
Definition Yj84(f:funname)(args:list(exp 64)):=Yj7n args&&Nat.eqb(List.length args)1.
Definition Yj85(names:list funname)(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "htab_set")then YcNa Ysw args||YcNa block_reads args else
existsb(fun g=>bool_decide(f=g))names&&Yj84 f args.
Definition Yj86(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "record_pre_state_read")then Yj84 f args else
if bool_decide(f=strlit "htab_get")then true else false.
Example lookup_walks:
(let ok:=fun names=>walk[strlit "addr"]site_mark plain Yj83 YCZ Yj86(Yj85 names)in
ok[]record_read=true/\ok[strlit "record_pre_state_read"]prestate=true/\ok[strlit "get_pre_state_account_optional"](YmT query)=true) /\
arithmetic_reader 10(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example lookup_decls:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(record_read,One)) /\
FLOOKUP Yh(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(prestate,One)) /\
FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(query,One)) /\
FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(get_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Lookup.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Lemma Yj87(u z:S)ls:history_relocation_step log(set_locals ls(dec_clock u))z bs tx msg fence first ->history_relocation_step log u z bs tx msg fence first.
Proof. exact(Yj7e bs tx log msg fence first u(set_locals ls(dec_clock u))z(Yj7d bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma Yj88(u:S)key args b ls rt:mapped u ->Pk u ->Key u key ->Ya u(strlit "addr")key ->YcNa Ysw args||YcNa block_reads args=true ->QJ.entry_call u(strlit "htab_set")args b ls rt ->forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Match Enter.
assert(Fields:exists field,(field=Ysw \/field=block_reads) /\args=Ym8 field).
{ apply orb_true_iff in Match as[H|H];apply YcNc in H;eauto. }
destruct Fields as(field&Kind& ->).
destruct(YAl u field b ls rt(proj1 M)Enter)as(-> &holder&tab&k&Entry&Arg).
set(e:=set_locals ls(dec_clock u))in*.
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(Yj7s bs tx log msg fence first u ls key K)as Ke.
destruct(Yj6j O ws item bs pl rows n bo arr tx log buf msg fence first e Pe)as(Bs&Ts).
refine(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first e(proj1 M)Pe _).
destruct Kind as[->| ->];cbn[YDU YUy]in Entry,Arg;destruct Entry as(G&_&Cell&T&Ky&V);unfold Ya in A,Arg;rewrite A in Arg;injection Arg as<-.
- rewrite Ts in G;injection G as<-.
exact(Yj6z O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_introl Cell)T Ky V).
- rewrite Bs in G;injection G as<-.
exact(Yj6z O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_intror Cell)T Ky V).
Qed.
Lemma Yj89 names(en:S)key body:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->walk[strlit "addr"]site_mark plain Yj83 YCZ Yj86(Yj85 names)body=true ->
(forall f args,List.In f names ->Yj84 f args=true ->forall u b ls rt,mapped u ->Inv en key u ->QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t) ->
~stopped(fst(evaluate(body,en))) ->forall q t,reached body en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Walk Helper Calm q t.
assert(Same:forall s t:S,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s u D Dm B Loc(Ps&Ks&As).
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s u D Dm B Ps)|].
split;[exact(Yj7e bs tx log msg fence first en s u Ks(Yj7d bs tx log msg fence first s u D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
refine(Yj7V[strlit "addr"]site_mark plain Yj83 YCZ Yj86(Yj85 names)body en(Inv en key)good(proj1 M)(proj1 site_mark_checks)Same _ _ _ _ body Walk en q t(reached_root _ _)Calm _).
- intros p s u Leaf At Is Run.
destruct p;try discriminate Leaf;destruct o as[[[dst|][h|]]|];try discriminate Leaf.
cbn[Yj83]in Leaf;apply andb_true_iff in Leaf as(F0&Args);apply bool_decide_spec in F0;subst m.
apply YcNc in Args;subst l.
destruct Is as(Ps&Ks&As).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yj7H O ws item bs pl rows n bo arr tx log buf msg fence first Layout s u key Ms Ps(YSC bs tx log msg fence first en s key Ks K)As Run)as(Pu&Ku).
split;[exact Pu|split;[exact(Yj7e bs tx log msg fence first en s u Ks Ku)|]].
destruct(YbE _ _ _ _ _ Run Logic.I)as(_&_&_&_&_&w&_&_&_&_& ->);exact As.
- intros p u f args b ls rt v z Eff Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj86 in Eff.
destruct(bool_decide(f=strlit "record_pre_state_read"))eqn:F1.
+apply bool_decide_spec in F1;subst f;unfold Yj84 in Eff;apply andb_true_iff in Eff as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
destruct(Yj7I O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ z key v Me Pe Ke Ae Ev)as(Pz&Kz).
split;[exact(Yj80 O ws item bs pl rows n bo arr tx log buf msg fence first z(locals u)Pz)|].
split;[|exact(proj2(proj2 Iu))].
refine(Yj81 bs tx log msg fence first en z(locals u)(Yj7e bs tx log msg fence first en u z(proj1(proj2 Iu))(Yj87 u z ls Kz))).
+destruct(bool_decide(f=strlit "htab_get"))eqn:F2;[|discriminate Eff].
apply bool_decide_spec in F2;subst f.
pose proof Enter as(vs&_&Look&_).
pose proof(YbV 10 _(proj2 lookup_walks)vs b ls rt ltac:(rewrite<-(proj1 Mu);exact Look)_ _ _(proj1 Mu:code(set_locals ls(dec_clock u))=Yh)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same u(set_locals(locals u)z)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt v z N Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj85 in N;destruct(bool_decide(f=strlit "htab_set"))eqn:F0.
+apply bool_decide_spec in F0;subst f.
exact(Yj88 u key args b ls rt Mu(proj1 Iu)(Yj7r O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)(proj2(proj2 Iu))N Enter).
+apply andb_true_iff in N as(I&Good);apply existsb_exists in I as(g&I&E);apply bool_decide_spec in E;subst g.
exact(Helper f args I Good u b ls rt Mu Iu Enter v z Ev).
- intros;discriminate.
- exact(conj P(conj(Yj7d bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
Qed.
Lemma Yj8A(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->
~stopped(fst(evaluate(record_read,en))) ->forall q t,reached record_read en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(Yj89[]en key record_read M P K A(proj1(proj1 lookup_walks))_).
intros f args[].
Qed.
Lemma Yj8B(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->
~stopped(fst(evaluate(prestate,en))) ->forall q t,reached prestate en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(Yj89[strlit "record_pre_state_read"]en key prestate M P K A(proj1(proj2(proj1 lookup_walks)))_).
intros f args[<-|[]]Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj8A _ key Me Pe Ke Ae(Yj7M _ _ _ _ Ev)).
Qed.
Lemma Yj8C(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->
~stopped(fst(evaluate(YmT query,en))) ->forall q t,reached(YmT query)en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(Yj89[strlit "get_pre_state_account_optional"]en key(YmT query)M P K A(proj2(proj2(proj1 lookup_walks)))_).
intros f args[<-|[]]Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt prestate 1 First Len(proj1(proj2 lookup_decls))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj8B _ key Me Pe Ke Ae(Yj7M _ _ _ _ Ev)).
Qed.
 
Theorem Yj8D(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->
~stopped(fst(evaluate(query,en))) ->forall q t,reached query en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Calm q t At Mark.
rewrite(proj1 installed_account_marks)in At,Calm.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(x&u&Edge&Tail)].
- rewrite<-(proj1 installed_account_marks);exact(Yj7c O ws item bs pl rows n bo arr tx log buf msg fence first en key P K A).
- inversion Edge;subst.
+destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[vm_compute in Mark;discriminate Mark|].
unfold YdZ in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call ?w0 _ ?args ?b ?ls ?rt|- _=>refine(Yj88 w0 key args b ls rt M P K A _ E q t Rest Mark);vm_compute;reflexivity end.
+match goal with E:evaluate(_,en)=(None,u) |- _=>rename E into Run end.
destruct(Yj7H O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u key M P K A Run)as(Pu&Ku).
assert(Au:Ya u(strlit "addr")key)by(destruct(YbE _ _ _ _ _ Run Logic.I)as(_&_&_&_&_&w&_&_&_&_& ->);exact A).
refine(Yj8C u key(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Pu(YSC bs tx log msg fence first en u key Ku K)Au _ q t Tail Mark).
intro B;apply Calm;refine(Yj7L _ _ _ _ _ Edge B);reflexivity.
Qed.
End Lookup.
End Qcpl.
Module Qcpm.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qhv Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qiw Qci Qax Qbj Qbe Qqq Qtx Q1O QagO Qbo Qad QzJ QbHu Q3X Qjn Qav QbS Qkj Qeb.
Local Abbreviation get_account:=(Yi guestFn_get_account).
Local Abbreviation create:=(Yi guestFn_create_ether).
Local Abbreviation clear_account:=(Yi guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yi guestFn_acct_copy).
Lemma Yj8E f dst args(s:S)r t:evaluate(panLang.Call(Some(Some(Local,dst),None))f args,s)=(r,t) ->
(forall v,r<>Some(panSem.Return v)) /\
(r=None ->exists b ls rt v u,QJ.entry_call s f args b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_var dst v(set_locals(locals s)u)).
Proof.
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as<- <-;split;intros;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as<- <-;split;intros;discriminate].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;split;intros;discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];repeat match type of Run with context[if ?c then _ else _]=>destruct c end;injection Run as<- <-;split;intros;try discriminate.
exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]].
Qed.
Lemma Yj8F f args(s:S)r t:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->~stopped r ->r=None/\exists b ls rt v u,QJ.entry_call s f args b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_locals(locals s)u.
Proof.
intros Run Calm;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as<- <-;contradiction(Calm Logic.I)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as<- <-;contradiction(Calm Logic.I)].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction(Calm Logic.I)|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];repeat match type of Run with context[if ?c then _ else _]=>destruct c end;injection Run as<- <-;try contradiction(Calm Logic.I).
split;[reflexivity|exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]]].
Qed.
Definition Yj8G(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,dst),None))f[]=>bool_decide(f=strlit "acct_empty")&&bool_decide(dst=strlit "a")|_=>false end.
Definition Yj8H(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account_optional")&&Yj84 f args.
Definition Yj8I(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "get_account")then Yj84 f args else bool_decide(f=strlit "destroy_storage").
Definition commits(p:prog 64):bool:=match p with
Seq(panLang.Call(Some(None,None))f[Var Local x;Var Local y])(panLang.Return(panLang.Const _))=>bool_decide(f=strlit "modify_state_commit")&&bool_decide(x=strlit "addr")&&bool_decide(y=strlit "a")|_=>false end.
Definition Yj8J(p:prog 64):bool:=match p with
panLang.Store(Op asm.Add[Var Local a;panLang.Const off])_=>bool_decide(a=strlit "a")&&(w2n off<=?56)|_=>false end.
Definition copied(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f[Var Local _])as c)q=>bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(site_mark p)&&excludes_site site_mark plain c&&walk[strlit "addr";strlit "a"]site_mark plain Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q&&exits[strlit "addr";strlit "a"]Yj8J commits(YXB(fun _ _=>false)Y1Q)q|_=>false end.
Example credit_walks:
(walk[strlit "addr"]site_mark plain Yj8G YCZ(YXB Yj8H Y1Q)Yj8H get_account=true/\
exits[strlit "addr"]Yj8G YCZ(YXB Yj8H Y1Q)get_account=true) /\
forallb(fun p=>walk[strlit "addr"]site_mark plain YCZ copied(YXB Yj8I Y1Q)Yj8I p&&exits[strlit "addr"]YCZ copied(YXB Yj8I Y1Q)p)[create;clear_account]=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(create,One)) /\
FLOOKUP Yh(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Credit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Phase:=(phase O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
 
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Definition Yzx p s:=reached Yb4 caller p s/\reached QG.entry_call start p s.
Lemma Yj8K p s q t:Yzx p s ->reached p s q t ->Yzx q t.
Proof. intros(A&B)Tail;exact(conj(Yn _ _ _ _ _ _ A Tail)(Yn _ _ _ _ _ _ B Tail)). Qed.
Lemma Yj8L p s:Yzx p s ->mapped s.
Proof. exact(fun At=>path_mapped _ _ _ _ M0(proj2 At)). Qed.
Theorem Yj8M(en:S)key:Yzx query en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule query en.
Proof.
intros At P K A v z Run.
split;[|exact(Query en key v z(proj1 At)P A K Run)].
exact(Yj8D O ws item bs pl rows n bo arr tx log buf msg fence first Layout en key(Yj8L _ _ At)P K A(Yj7M _ _ _ _ Run)).
Qed.
Theorem Yj8N(en:S)key:Yzx get_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule get_account en.
Proof.
intros Here0 P K A.
pose proof(Yj8L _ _ Here0)as M.
refine(Yj7j O ws item bs pl rows n bo arr tx log buf msg fence first en key get_account Yj8G YCZ Yj8H Y1Q M P A(proj1(proj1 credit_walks))(proj2(proj1 credit_walks))_ ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
- intros p s t Leaf At(Ps&Ks&As)Run.
destruct p;try discriminate Leaf;destruct o as[[[[[]dst]|][h|]]|];try discriminate Leaf;destruct l;try discriminate Leaf.
cbn[Yj8G]in Leaf;apply andb_true_iff in Leaf as(F0&D0);apply bool_decide_spec in F0,D0;subst.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Ps as((RM&_) &_);pose proof Layout as(_&_&_&_&_&Sponge&_).
destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
pose proof(proj2(Yj8K _ _ _ _ Here0 At))as Src.
destruct(returning_empty_account_heap_frame start s t hp M0 Base Src Ptr Al Lim ltac:(lia)Run)as(top&Hf&_).
destruct(Yj82 O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top Ps Hf)as(Pt&Kt).
{ intros k I;refine(Ygaw s t Ms Run k _);cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
split;[exact Pt|split;[exact(Yj7e bs tx log msg fence first en s t Ks Kt)|]].
destruct(proj2(Yj8E _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&w&u&_&_& ->).
unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact As].
- intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj8H in Name;apply andb_true_iff in Name as(F0&Good);apply bool_decide_spec in F0;subst f.
apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt query 1 First Len(proj1(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
refine(Yj8M _ key _ Pe Ke Ae).
refine(Yj8K _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
 
Local Definition Yj8O(z:S)hp top key(s:S):=table_heap_frame z s hp top/\(forall k,List.In k YTW ->FLOOKUP(globals s)k=FLOOKUP(globals z)k) /\
Ya s(strlit "addr")key/\Ya s(strlit "a")hp.
Lemma Yj8P(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->commits p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0&X) &Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->b=commit/\Rule commit(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(Yj7q s _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> &Ae&_).
split;[reflexivity|].
exact(commit_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key(Yj7t s ls M)
(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(Yj7s bs tx log msg fence first s ls key K)Ae). }
set(c:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])in*.
assert(Body:forall r u,evaluate(c,s)=(r,u) ->~stopped r ->r=None/\Pk u/\keep s u).
{ intros r u Run Calm;destruct(Yj8F _ _ _ _ _ Run Calm)as(-> &b&ls&rt&v&y&Enter&Ev& ->).
split;[reflexivity|];destruct(Enters b ls rt Enter)as(-> &R);destruct(R v y Ev)as(_&Pw&Kw).
split;[exact(Yj80 O ws item bs pl rows n bo arr tx log buf msg fence first y _ Pw)|].
exact(Yj81 bs tx log msg fence first s y _(Yj87 bs tx log msg fence first s y ls Kw)). }
split.
- intros Calm q t At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[vm_compute in Mark;discriminate Mark|].
inversion Edge;subst.
+destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[vm_compute in Mark;discriminate Mark|].
assert(CalmC:~stopped(fst(evaluate(c,u)))).
{ intro B;apply Calm;refine(Yj7L _ _ _ _ _ Edge B);reflexivity. }
unfold c in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt|- _=>destruct(Enters y ls rt E)as(-> &R);destruct(evaluate(c,u))as[rc uc]eqn:Ec;destruct(Yj8F _ _ _ _ _ Ec CalmC)as(_&b' &ls' &rt' &v' &w' &E' &Ev' &_);destruct E as(vs1&A1&L1&_);destruct E' as(vs2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;exact(proj1(R v' w' Ev')q t Rest Mark)end.
+destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&_)];[vm_compute in Mark;discriminate Mark|inversion Inner].
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[r u]eqn:E.
assert(Calm:~stopped r).
{ intro B;destruct r as[r|];[|exact B];injection Run as -> <-;exact B. }
destruct(Body r u eq_refl Calm)as(-> &Pu&Ku).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[|discriminate Run];injection Run as _<-.
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first u(empty_locals u)eq_refl eq_refl eq_refl Pu)|].
exact(Yj7e bs tx log msg fence first s u(empty_locals u)Ku(Yj7d bs tx log msg fence first u(empty_locals u)eq_refl eq_refl eq_refl)).
Qed.
 
Definition anchored(a:S)(p:prog 64)(s:S):Prop:=
(~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\
(forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z/\keep a z).
Section Tail.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(a s:S)(L:S->Prop).
Theorem Yj8Q:mapped s ->L s ->
(forall t,L t ->Pk t/\keep a t) ->walk K site_mark plain leaf cut effectb nested p=true ->exits K leaf cut effectb p=true ->
(forall u t,Yy t=Yy u ->memaddrs t=memaddrs u ->be t=be u ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals u)k) ->L u ->L t) ->
(forall q u t,leaf q=true ->reached p s q u ->L u ->evaluate(q,u)=(None,t) ->L t) ->
(forall q u f args b ls rt v t,effectb f args=true ->YN q f args ->reached p s q u ->L u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t)) ->
(forall q u f args b ls rt,nested f args=true ->YN q f args ->reached p s q u ->L u ->QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q0 t0,reached b(set_locals ls(dec_clock u))q0 t0 ->site_mark q0=true ->good q0 t0) ->
(forall q u,cut q=true ->reached p s q u ->L u ->Phase q u) ->anchored a p s.
Proof.
intros M Init Out Walk Exits Same Leaves Effects Nested Cut.
split.
- intros Calm q t.
refine(Yj7V K site_mark plain leaf cut effectb nested p s L good(proj1 M)(proj1 site_mark_checks)Same Leaves Effects _ _ p Walk s q t(reached_root _ _)Calm Init).
+intros q0 u f args b ls rt v z N Here At Lu Enter Ev;exact(Nested q0 u f args b ls rt N Here At Lu Enter v z Ev).
+intros q0 u C At Good Lu;exact(proj1(Cut q0 u C At Lu)Good).
- intros v z Run.
refine(exits_sound K leaf cut effectb p s L(fun t=>Pk t/\keep a t)Same _ Out Leaves Effects _ p Exits s z v(reached_root _ _)Init Run).
+intros u t D Dm B(Pu&Ku).
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B Pu)|].
exact(Yj7e bs tx log msg fence first a u t Ku(Yj7d bs tx log msg fence first u t D Dm B)).
+intros q u w t C At Lu Ev;destruct(proj2(Cut q u C At Lu)w t Ev)as(Pt&Kt).
exact(conj Pt(Yj7e bs tx log msg fence first a u t(proj2(Out u Lu))Kt)).
Qed.
End Tail.
Lemma Yj8R c q s:code s=Yh ->excludes_site site_mark plain c=true ->
(forall v t,evaluate(c,s)<>(Some(panSem.Return v),t)) ->site_mark(Seq c q)=false ->
(forall u,evaluate(c,s)=(None,u) ->anchored s q u) ->Phase(Seq c q)s.
Proof.
intros C Off Plain Unmarked Next;split.
- intros Calm q0 t At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
+pose proof(YaU site_mark plain(proj1 site_mark_checks)_ _ _ _ C Off Tail);congruence.
+match goal with E:evaluate(c,s)=(None,u) |- _=>refine(proj1(Next u E)_ q0 t Tail Mark)end.
intro B;apply Calm;refine(Yj7L _ _ _ _ _ Edge B);reflexivity.
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[res|]u]eqn:E.
+injection Run as -> ->;contradiction(Plain v z eq_refl).
+exact(proj2(Next u eq_refl)v z Run).
Qed.
 
Lemma Yj8S(s u:S)hp top key q:mapped u ->Pk s ->Key s key ->Yj8O s hp top key u ->w2n hp+56<=w2n Yz ->walk[strlit "addr";strlit "a"]site_mark plain Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q=true ->exits[strlit "addr";strlit "a"]Yj8J commits(YXB(fun _ _=>false)Y1Q)q=true ->anchored s q u.
Proof.
intros M P K Init Room Walk Exits.
assert(Out:forall t,Yj8O s hp top key t ->Pk t/\keep s t).
{ intros t(H&Names&_);exact(Yj82 O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,Yy t=Yy x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->Yj8O s hp top key x ->Yj8O s hp top key t).
{ intros x t D Dm B Loc(H&Names&A1&A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Mem,?Dm,?B;assumption. }
refine(Yj8Q[strlit "addr";strlit "a"]Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q s u(Yj8O s hp top key)M Init Out Walk Exits Same _ _ ltac:(intros;discriminate)_).
- intros p x t Leaf At(H&Names&A1&A2)Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[Yj8J]in Leaf;apply andb_true_iff in Leaf as(N0&Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(Yfik x t _ _ Run(proj2 Mx))as(Lo&G&Dm&B&Mem).
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold Ya in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt Yz)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YXB in Eff;cbn[Y1Q]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs&_&Look&_).
pose proof(YbV 10 f Eff vs b ls rt ltac:(rewrite<-(proj1 Mx);exact Look)_ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yh)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px&Kx).
exact(Yj8P x key p Mx Px(YSC bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C).
Qed.
Lemma Yj8T(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->copied p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[]dst]|][h|]]|];try discriminate Shape;destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[copied]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as(((((F0&X) &Un) &Off) &Walk) &Exits);apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
refine(Yj8R _ _ s(proj1 M)Off _ Un _).
- intros v t E;exact(proj1(Yj8E _ _ _ _ _ _ E)v eq_refl).
- intros u Run;destruct(proj2(Yj8E _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y3b s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(YdVq(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(Yj8S s u hp(Yab hp(n2w 56))key _ _ P K _ _ Walk Exits);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+constructor.
*exact Ptr.
*unfold Yo;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
*exact(Ylx hp(n2w 56)).
*lia.
*apply Other;discriminate.
*apply Other;discriminate.
*subst u;exact Dm.
*subst u;exact B.
*intros y Low;subst u;exact(Mem y(or_introl Low)).
+intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
Lemma Yj8U(en:S)key p:List.In p[create;clear_account] ->Yzx p en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule p en.
Proof.
intros I0 Here0 P K A.
pose proof(Yj8L _ _ Here0)as M.
pose proof(proj2 credit_walks)as W;rewrite List.forallb_forall in W;specialize(W p I0);apply andb_true_iff in W as(Walk&Exits).
assert(CutPhase:forall q s,copied q=true ->reached p en q s ->Inv en key s ->Phase q s).
{ intros q s C At Is;exact(Yj8T s key q(path_mapped _ _ _ _ M At)(proj1 Is)(Yj7r O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C). }
refine(Yj7j O ws item bs pl rows n bo arr tx log buf msg fence first en key p YCZ copied Yj8I Y1Q M P A Walk Exits
ltac:(intros;discriminate)ltac:(intros;discriminate)_ _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:Yzx b(set_locals ls(dec_clock u))).
{ refine(Yj8K _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
unfold Yj8I in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
+apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj8N _ key Edge Pe Ke Ae).
+apply bool_decide_spec in Name;subst f.
destruct(Y3b u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
exact(Yj7y O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(Yj7t u ls Mu)
(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))).
- intros q s v t C At Is Run;exact(proj2(CutPhase q s C At Is)v t Run).
- intros q s C At Calm Is;exact(proj1(CutPhase q s C At Is)Calm).
Qed.
Theorem Yj8V(en:S)key:Yzx create en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule create en.
Proof. exact(Yj8U en key create(or_introl eq_refl)). Qed.
Theorem clear_rule(en:S)key:Yzx clear_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule clear_account en.
Proof. exact(Yj8U en key clear_account(or_intror(or_introl eq_refl))). Qed.
End Credit.
End Qcpm.
Module Qcpn.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA QcmS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qiw Qci Qax Qbj Qbe Qkj QiA Qao.
Local Abbreviation create:=(Yi guestFn_create_ether).
Local Abbreviation clear_account:=(Yi guestFn_clear_account_preserving_balance).
Definition account_writer(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "create_ether")||bool_decide(f=strlit "clear_account_preserving_balance").
Definition store_leaf(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.
Section Prefix.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
 
Definition Yj8W:=forall p u f args b ls rt,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Lemma Yj8X p u f args b ls rt:account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->forall key,Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->rule O ws item bs pl rows n bo arr tx log buf msg fence first b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Enter P key K A.
assert(Here0:Yzx start caller b(set_locals ls(dec_clock u))).
{ split.
- eapply reached_child;[exact At|].
destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(Yn _ _ _ _ _ _ Root(Y6Z _ _ _ _ _ _ _ _ _ _ At Here Enter)). }
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(Yj7s bs tx log msg fence first u ls key K)as Ke.
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(Yj8V O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(clear_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
Qed.
End Prefix.
End Qcpn.
Module Qcpo.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA QeQ QjS Qsq Qa9 Qcp Qbd QcK Qbq Qbh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qb2y QeI QQ2 Qea QlH Qd6 Qcu Qmj.
Section Region.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
 
Theorem Yj8Y(s t:S):Pk s ->Ybv t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Y7 t bs tx msg fence first O ->
(forall k,List.In k YTW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->exists top,Yo t top/\w2n hp<=w2n top) ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
(forall b len a,YZ item b len ->w2n arr+128<=w2n b ->YB b len a ->memory t a=memory s a) ->Pk t.
Proof.
intros P Ix Own Names Dom Byte Heap Early High.
pose proof(Yj6I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P)as(WsLow&WsTop).
pose proof(Yj6K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Layout P)as Pre.
destruct P as(_&_& (J&Cap&Sk) & (hp&H&Al&Lim&Low&C) &Place).
destruct Layout as(_&_&_&_&_&_&Seg&_).
destruct(Heap hp H)as(top&Top&Grow).
split;[exact Ix|split;[exact Own|split;[|split]]].
- unfold Yj6F.
split;[rewrite Names by(cbn;tauto);exact J|split;[rewrite Names by(cbn;tauto);exact Cap|]].
unfold sk_key in*;rewrite Names by(cbn;tauto);exact Sk.
- destruct Own as(h&_&_&_&Ptr&A&Max&_).
unfold Yo in Ptr,Top;rewrite Top in Ptr;injection Ptr as<-.
exists top;refine(conj Top(conj A(conj Max(conj Low _)))).
refine(Yiz s t hp top ws item C Grow(Names(strlit "ws")ltac:(cbn;tauto))Dom Byte _).
intros b len a Reg Cell;destruct Reg as[(-> & ->)|I].
+apply Early;unfold YB in Cell;lia.
+destruct(Seg b len I)as[Lo|Hi];[|exact(High b len a I Hi Cell)].
apply Early;[|unfold YB in Cell;lia].
pose proof C as(_&_&_&Room&Ready).
pose proof(YtY s hp item Ready b len I);unfold YB in Cell;lia.
- refine(Yhe s t ws bs item _ pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Pre Place _).
intros a L U;apply Early;lia.
Qed.
Variable W:word 64->N->Prop.
 
Definition YKP:=forall b len,W b len ->
(exists B L,O B L/\w2n B<=w2n b/\w2n b+len<=w2n B+L) /\w2n bs+80<=w2n b/\(w2n b+len<=w2n tx \/w2n msg+176<=w2n b) /\
forall c k,YZ item c k ->w2n arr+128<=w2n c ->YV b len c k.
Definition outside(a:word 64):=forall b len,W b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.
Hypothesis Free:YKP.
Section Step.
Variables(s t:S)(hp stop:word 64).
Hypotheses(P:Pk s)(Ptr:Yo s hp)(Stop:Yo t stop)(Al:aligned 3 stop)(Span:w2n hp<=w2n stop<=w2n Yz).
Hypothesis Names:forall k,List.In k(strlit "bs"::strlit "ts"::YTW) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Hypotheses(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Hypothesis Early:w2n YG<=w2n ws.
Hypothesis Write:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside a ->memory t a=memory s a.
Lemma Yj8Z:w2n YG<=w2n bs.
Proof. exact(proj1(proj2(proj2(proj2(proj2(proj2 Layout)))))). Qed.
Lemma Yj8a a:w2n a+8<=w2n bs+80 ->outside a.
Proof. intros L b len I;destruct(Free b len I)as(_&Lo&_);lia. Qed.
Lemma Yj8b a:w2n tx<=w2n a ->w2n a+8<=w2n msg+176 ->outside a.
Proof. intros L U b len I;destruct(Free b len I)as(_&_& [Hi|Hi] &_);lia. Qed.
Lemma Yj8c r:Ybd s hp r ->Yaw O r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros Ready Away b len a Seg Cell;pose proof Yj8Z as Front.
assert(Low:O(n2w 88)(w2n bs+80-88)).
{ apply(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layout)))))));left;left;left;right;right;right;right;right;split;reflexivity. }
pose proof(Away _ _ b len Low Seg)as Gap;unfold YV in Gap;change(w2n(n2w 88:word 64))with 88 in Gap.
destruct Ready as(B&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live B Wide b len Seg)as(Lo88&L24&End).
apply Write;[unfold YB in Cell;lia|unfold YB in Cell;lia|].
intros c k I;destruct(Free c k I)as((Q&L&Own&Lo&Hi) &_).
specialize(Away Q L b len Own Seg);unfold YV in Away;unfold YB in Cell;lia.
Qed.
 
Lemma slot_row base rs items r:List.Forall2(YaR s base)rs items ->List.In r items ->exists spec,List.In spec rs/\Yj s base(record_offset spec)=Word(Yx r).
Proof.
induction 1 as[|spec item0 rs0 items0 Row _ IH];intros[];[subst item0|].
- destruct Row as((_&F0) &_);exists spec;split;[left;reflexivity|exact F0].
- destruct(IH ltac:(assumption))as(q&I&E);exists q;split;[right;exact I|exact E].
Qed.
Lemma Yj8d base rs items spec v:List.Forall2(YaR s base)rs items ->List.In spec rs ->Yj s base(record_offset spec)=Word v ->exists r,List.In r items/\Yx r=v.
Proof.
intros Bind Member Field;destruct(Ybn s base rs items spec Bind Member)as(pre&r&post&E& ((_&F0) &_)).
exists r;split;[rewrite E;apply in_elt|unfold Yj in Field;pose proof(eq_trans(eq_sym F0)Field)as X;injection X as X;exact X].
Qed.
Lemma slot_apart base rs q spec:
(base,rs)=(bs,block_rows++[YaF]) \/(base,rs)=(tx,tx_rows) \/(base,rs)=(msg,message_access_rows) ->List.In spec rs ->Yj s base(record_offset spec)=Word(Yx q) ->Ybd s hp q ->Yaw O q.
Proof.
intros Which In0 Slot Row.
pose proof P as(_& (h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_&Bounds) &_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Hit:exists r,List.In r((old++fresh)++warm) /\Yx r=Yx q).
{ destruct Which as[E|[E|E]];injection E as -> ->.
- destruct(Yj8d bs _ _ spec _ Block In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(Yj8d tx _ _ spec _ Tx In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(Yj8d msg _ _ spec _ Warm In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;auto. }
destruct Hit as(r&I&E);destruct(proj1 Gr r I)as(Ready&Away).
rewrite(Ya8 s hp hp q r Row Ready(eq_sym E));exact Away.
Qed.
Lemma Yj8e X:Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X.
Proof.
intros Own.
destruct Own as(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as Small;pose proof Yj8Z as Front.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r&b&k&I&Seg&Cell)]]].
- apply Write;[| |apply Yj8a];unfold YB in*;lia.
- apply Write;[| |apply Yj8b];unfold YB in*;lia.
- apply Write;[| |apply Yj8b];unfold YB in*;lia.
- destruct(proj1 Gr r I)as(Ready&_).
enough(Good:Yaw O r)by exact(Yj8c r Ready Good b k a Seg Cell).
apply in_app_or in I as[I|I];[apply in_app_or in I as[I|I]|].
+destruct(slot_row bs _ _ r Block I)as(spec&Is&Slot);exact(slot_apart bs _ r spec(or_introl eq_refl)Is Slot Ready).
+destruct(slot_row tx _ _ r Tx I)as(spec&Is&Slot);exact(slot_apart tx _ r spec(or_intror(or_introl eq_refl))Is Slot Ready).
+destruct(slot_row msg _ _ r Warm I)as(spec&Is&Slot);exact(slot_apart msg _ r spec(or_intror(or_intror eq_refl))Is Slot Ready). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Names by(cbn;tauto);exact Bs|split;[rewrite Names by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len Q;specialize(Bounds b len Q);lia]].
apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem Yj8f:Pk t.
Proof.
pose proof(Yj8e O(proj1(proj2 P)))as OwnT;pose proof Yj8Z as Front.
pose proof P as((RM&Ix&Fl&Lk) &Own&Nm&Live&Place).
pose proof Layout as(_&_&_&_&_&Sponge&Gaps&Sub).
pose proof Own as(h&old&fresh&warm&H&_&_&BsTx&TxFence&FenceMsg&MsgFirst&FirstHp&_).
pose proof(Yc3 s hp h Ptr H)as E;subst h;clear H.
pose proof(w2n_lt hp)as Small.
assert(Base:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len)by(intros b len I;exact(Sub b len(or_introl I))).
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Write;[| |apply Yj8b];rewrite Yq by lia;lia. }
refine(Yj8Y s t P _ OwnT(fun k I=>Names k(or_intror(or_intror I)))Dom Byte _ _ _).
- split;[exact(YdY t bs tx msg fence first O _ Base OwnT)|split;[|split]].
+refine(Ydbu s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop RM Ix Ptr Stop(proj1 Span)Dom Byte(Cells 8 ltac:(lia))_ _).
*unfold Yj;apply Write;[| |apply Yj8a];rewrite Yq by lia;lia.
*intros base off q Which Slot Row _ b len a Seg Cell.
enough(Good:Yaw O q)by exact(Yj8c q(proj1 Row)Good b len a Seg Cell).
destruct Which as[(-> & ->)|(-> & ->)].
-- exact(slot_apart bs _ q YaF(or_introl eq_refl)ltac:(apply in_or_app;right;left;reflexivity)(proj2 Slot)(proj1 Row)).
-- exact(slot_apart tx _ q(Build_record_table 8 20 24 32)(or_intror(or_introl eq_refl))ltac:(left;reflexivity)(proj2 Slot)(proj1 Row)).
+apply(YhK s t tx Fl);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
+intros spec I;destruct(Lk spec I)as(h&row&H&Slot&Row).
pose proof(Yc3 s hp h Ptr H)as E;subst h.
exists stop,row;split;[exact Stop|split;[rewrite Cells by(clear -I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate);exact Slot|]].
apply(YqF t hp stop row(proj1 Span)).
apply(Yeq s t hp row Row Dom Byte).
pose proof(slot_apart tx _ row spec(or_intror(or_introl eq_refl))I Slot(proj1 Row))as Good.
exact(Yj8c row(proj1 Row)Good).
- intros q Hq;pose proof(Yc3 s hp q Ptr Hq)as E;subst q;exists stop;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[lia|lia|apply Yj8a;lia].
- intros c k a Seg Hi Cell;pose proof(proj1(proj2(proj2 Layout)));apply Write.
+destruct Layout as(_&_&A1&_&A2&_);unfold YB in Cell;lia.
+destruct Own as(h' &_&_&_&H' &_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc3 s hp h' Ptr H')as E;subst h'.
destruct(Fit c k(Sub c k(or_intror(or_intror Seg))))as(_&_&End);unfold YB in Cell;lia.
+intros b len I;destruct(Free b len I)as(_&_&_&Away);specialize(Away c k Seg Hi).
unfold YV in Away;unfold YB in Cell;lia.
Qed.
Lemma region_key k:YuQ bs tx msg fence first s k ->YuQ bs tx msg fence first t k.
Proof. intros[Low|(Al3&X&Own&I)];[now left|right;exact(conj Al3(ex_intro _ X(conj(Yj8e X Own)I)))]. Qed.
End Step.
End Region.
End Qcpo.
Module Qcpp.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qss.
Import Qvt.
Import QdA.
Import Qaw QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO QbJ Qk8 QoE Qng QaL QfT Qdf QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qj1 QmV QG Qaj Qav.
Import QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm.
Local Opaque evaluate Yh.
 
Definition YNp low(value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n Yz/\aligned 3 hp.
Lemma Yj8g {F} low(s t:state 64 F)w v:Ya s(strlit "m")w ->low<=w2n w<=w2n Yz/\aligned 3 w ->evaluate(Yi guestFn_heap_release,s)=(Some(panSem.Return v),t) ->YjJ(YNp low)t.
Proof.
intros W B R;unfold Yi in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma Yj8h {F} low(s t:state 64 F)f ps p rt tag v:List.In f Yb21 ->FLOOKUP Yh f=Some(ps,(p,rt)) ->code s=Yh ->YjJ(YNp low)s ->evaluate(p,s)=(Some(Exception tag v),t) ->YjJ(YNp low)t.
Proof.
intros In Decl C(hp&Ptr&Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yaz9)by(cbv[Yb21 Yaz9 List.map List.In]in*;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold YazA in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(Yaz8 _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma Yj8i {F} low lower f args b ls sh(s:state 64 F):List.In f Yb21 ->f<>strlit "mem_init" ->lookup_code Yh f args=Some(b,(ls,sh)) ->code s=Yh ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n Yz/\aligned 3 w) ->Ybd9(YNp low)lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yb2K body false(Yb2L f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn[Yb21 List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];[contradiction| |].
+assert(A:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ A Lookup)as(n&_&Arg& ->).
destruct(YdU(set_locals ls s)t n v C Arg E)as(hp&P&Room&Fit&_&_&G).
destruct Range as(w&Ptr& (Below&Upper) &_);rewrite P in Ptr;injection Ptr as ->.
exists(Yab w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);split;[lia|apply aligned_align]].
+destruct(Yd2 _ _ _ _ _ _ _ _ YafJ Lookup)as(w&_&W& ->).
refine(Yj8g low(set_locals ls s)t w v W(Marks _ eq_refl w W)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(Yj8h low(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition Yj8j lower:=forall p s args b ls sh w,reached root start p s ->Yb2F p args ->lower<=clock s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n Yz/\aligned 3 w.
Definition Yj8k lower:=forall k sh tail s,reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->YjJ(YNp low)s.
Lemma Yj8l lower:code start=Yh ->YjY[]root=true ->Yj8k(lower+1) ->Yj8j lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Yb1m root start(clock s)(ValWord w)).
{ destruct p;cbn[Yb2F]in Release;try contradiction;destruct Release as[-> ->].
- eapply Yb1y;eassumption.
- eapply Yb1z;eassumption. }
destruct Old as(st&k&mark_shape&tail&Earlier&Before&Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia))as(hp&P&Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem Yj8m:code start=Yh ->YjY[]root=true ->
(forall lower,Yj8j lower ->Yj8k lower) ->Yj8j 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->Yj8j lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(YaE _ _ _ _ Site);lia.
- apply(Yj8l lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
Hypothesis Code:code start=Yh.
Hypothesis NoInit:forall p s args,reached root start p s ->YN p(strlit "mem_init")args ->False.
Lemma Yj8n lower(Saved:Yj8j lower)p s q u:reached root start p s ->Yb2P p s q u ->Ybd9(YNp low)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here& (vs&Args&L&Clock) & ->).
pose proof(YP _ _ Code _ _ Site)as C;pose proof L as Lookup;rewrite C in Lookup.
refine(Yj8i low lower f vs q ls sh(dec_clock s)In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low ->w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+destruct p;exact Here.
+change(lower<=clock s-1)in Low;lia.
+exists vs;auto.
Qed.
Theorem Yj8o observer:forallb(YaG observer writer_family)(functions guestAst)=true ->YjY[]root=true ->Yhm root=true ->YjJ(YNp low)start ->forall p s,reached root start p s ->observer p=true ->YjJ(YNp low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:Yj8j 0).
{ apply(Yj8m Code Marks);intros lower Old k sh tail s Site Bound.
exact(YbdK root start lower(YNp low)Code(Yj8n lower Old)heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity)Bound). }
intros p s Site Mark;exact(YbdK root start 0(YNp low)Code(Yj8n 0 Saved)observer Table Init Pure p s Site Mark(N.le_0_l _)).
Qed.
End Floor.
Theorem Yj8p {F} p(s t:state 64 F)low ret:code s=Yh ->YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->YjJ(YNp low)s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YjJ(YNp low)t.
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:Yj8j p s low 0).
{ apply(Yj8m p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(YNp low)C(Yj8n p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH p s 0(YNp low)C(Yj8n p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem Yj8q {F} p(s t:state 64 F)low r:code s=Yh ->YjY[]p=true ->Yhm p=true ->excludes_site Yl1 Ymb p=true ->YjJ(YNp low)s ->evaluate(p,s)=(r,t) ->Y7z r ->YjJ(YNp low)t.
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:Yj8j p s low 0).
{ apply(Yj8m p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdK p s lower(YNp low)C(Yj8n p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbdH p s 0(YNp low)C(Yj8n p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Resume(N.le_0_l _)Init).
Qed.
End Qcpp.
Module Qcpq.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA QaL Qsq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qdx QaG Qac.
Section Carry.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable W:word 64->N->Prop.
Hypothesis Free:YKP O item bs arr tx msg W.
 
Definition steady(a:word 64):=(exists b len,O b len/\w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b/\YB b len a) /\
outside W a.
Definition carry(c u:S):=Pk u/\(forall k,Key c k ->Key u k) /\forall a,steady a ->memory u a=memory c a.
Lemma Yj8r c:Pk c ->carry c c.
Proof. intro P;split;[exact P|split;[auto|reflexivity]]. Qed.
Lemma Yj8s c u t:Yy t=Yy u ->memaddrs t=memaddrs u ->be t=be u ->carry c u ->carry c t.
Proof.
intros D Dm B(P&K&Sy);split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B P)|split].
- intros k Ck;exact(YSC bs tx log msg fence first u t k(Yj7d bs tx log msg fence first u t D Dm B)(K k Ck)).
- intros a A;rewrite<-(Sy a A);exact(f_equal(fun d=>fst d a)D).
Qed.
Lemma Yj8t c u t:carry c u ->Pk t ->keep u t ->carry c t.
Proof.
intros(P&K&Sy)Pt Kt;split;[exact Pt|split;[intros k Ck;exact(YSC bs tx log msg fence first u t k Kt(K k Ck))|]].
intros a A;pose proof(Sy a A)as E;destruct A as((b&len&I&J&Bk&Cell) &_).
rewrite(proj2(Kt O(proj1(proj2 P)))b len I(conj J Bk)a Cell);exact E.
Qed.
Lemma Yj8u c u hp a:carry c u ->Yo u hp ->steady a ->w2n bs+80<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros((_&Own&_) &_)H((b&len&I&J&_&Cell) &_).
destruct Own as(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Yc3 u hp hq H Hq)as E;subst hq;destruct(Fit b len I)as(_&_&End).
pose proof(proj1(proj2(proj2 Layout)))as Lg;unfold YB in Cell;lia.
Qed.
Theorem Yj8v c u t hp:carry c u ->Yo u hp ->YjJ(YNp(w2n hp))t ->
(forall k,List.In k(strlit "bs"::strlit "ts"::YTW) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->memaddrs t=memaddrs u ->be t=be u ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside W a ->memory t a=memory u a) ->carry c t.
Proof.
intros C H(stop&Stop&Span&Al)Names Dom Byte Write.
pose proof C as(P&K&Sy);split;[|split].
- exact(Yj8f O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write).
- intros k Ck;exact(region_key O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write k(K k Ck)).
- intros a A;rewrite<-(Sy a A);destruct(Yj8u c u hp a C H A)as(Lo&Hi).
apply Write;[|exact Hi|exact(proj2 A)].
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Layout))))));lia.
Qed.
Lemma Yj8w c u:carry c u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz.
Proof. intros((_& (hp&_&_&_&H&Al&Lim&_) &_) &_);exists hp;exact(conj H(conj Al Lim)). Qed.
 
Lemma YePX c u t a e dst:carry c u ->eval u a=Some(ValWord dst) ->(exists w,eval u e=Some(ValWord w)) ->evaluate(panLang.Store a e,u)=(None,t) ->(forall b,outside W b ->b<>dst) ->carry c t.
Proof.
intros C At(w&Val)Run Off;destruct(Yj8w c u C)as(hp&H&Al&Lim).
pose proof(proj2(Ybl _ _ _ _ Run))as G.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yj8v c u t hp C H _ _ Dom Byte _).
- exists hp;split;[rewrite G;exact H|split;[lia|exact Al]].
- intros k _;now rewrite G.
- intros b _ _ Out;exact(proj2(proj2(YbK u t a e dst w At Val Run))b(Off b Out)).
Qed.
End Carry.
End Qcpq.
Module Qcpr.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qcpb Qcpf Qcpg QaN QaC Qqo Qa0.
 
Section Spine.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Fixpoint spine_target(p:prog 64):option(prog 64):=if cut p then Some p else match p with|Dec x _ _ b=>if free_name K x then spine_target b else None|Seq a b=>if keeps K leaf effect a then spine_target b else None|DecCall x _ f args b=>if effect f args then if free_name K x then spine_target b else None else None|_=>None end.
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop).
Hypothesis coded:code start=Yh.
Hypothesis same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Theorem Yj8x p q:spine_target p=Some q ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->exists u z,caller_path cut q u p s/\L u/\evaluate(q,u)=(None,z) /\
Yy t=Yy z/\memaddrs t=memaddrs z/\be t=be z.
Proof.
induction p;intros Check st fin At Init Run;cbn[spine_target]in Check;match type of Check with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Stop end;try solve[injection Check as<-;exists st,fin;split;[now apply at_mark|repeat split;auto]];try discriminate Check.
- destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
apply bool_decide_spec in Shape.
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res w]eqn:B;injection Run as -> <-.
destruct(IHp Check(set_var m val st)w)as(u&z&Path&Lu&Ev&D);
[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact(Yj7Q K L same m val st Free Init)|exact B|].
exists u,z;split;[eapply after_dec;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
- destruct(keeps K leaf effect p1)eqn:Keep;[|discriminate Check].
destruct(Ya3 _ _ _ _ Run)as(mid&A&B).
assert(Lm:L mid).
{ refine(Yj7S K leaf effect root start L _ _ _ p1 Keep st mid _ Init A);first[eassumption|eapply reached_child;[exact At|apply seq_left_run]]. }
destruct(IHp2 Check mid fin)as(u&z&Path&Lu&Ev&D);[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ A)]|exact Lm|exact B|].
exists u,z;split;[eapply after_seq;eauto|auto].
- destruct(effect m0 l)eqn:Eff;[|discriminate Check];destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
destruct(IHp Check _ w(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2))
(Yj7Q K L same m v _ Free(effects(DecCall m s m0 l p)st m0 l body ls rt v u Eff(conj eq_refl eq_refl)At Init Enter B))C)as(x&z&Path&Lu&Ev&D).
exists x,z;split;[eapply after_bind;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
Qed.
End Spine.
End Qcpr.
Module Qcps.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qam Qbt Qao QSt Qfl QfE Qco QbL Qgo Qbw Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm Q1s QUI Qwa QaN Qkg Qc4.
 
Definition YPj(p:prog 64):=match p with DecCall _ _ f args _|panLang.Call _ f args=>account_writer f args|_=>false end.
Definition late f:=outside_transaction f&&negb(bool_decide(f=strlit "process_withdrawals")).
Definition receipt_rows:prog 64:=Seq YsG YAm.
Definition fixed_names:=strlit "bo"::strlit "be"::strlit "bs"::strlit "ts"::YTW.
Definition sender_args(args:list(exp 64)):=match args with|[Var Local k;_]=>bool_decide(k=strlit "sender")
|[panLang.Load One(Op asm.Add[Var Global k;panLang.Const w]);_]=>bool_decide(k=strlit "be") &&bool_decide(w=n2w 32)
|_=>false end.
Definition Yj8y f:=bool_decide(f=strlit "lst_new") ||bool_decide(f=strlit "encode_receipt").
Definition YXu(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "create_ether")then sender_args args else
YYy f|| (YSL f||Yj8y f).
Definition Yj8z(w:word 64):=existsb(fun c=>bool_decide(w=(n2w c:word 64)))[0;8;16;48].
Definition Yj90(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Global k;panLang.Const w])(Op _ _)=>bool_decide(k=strlit "bo") &&Yj8z w|_=>false end.
Definition before_leaf p:=Yj90 p||YdX0 p.
Definition Yj91(p:prog 64):=match p with|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "create_ether") &&sender_args args|_=>false end.
Definition Yfc p:=YsV p||Yj91 p.
Definition YXv:=[strlit "sender";strlit "index";strlit "out"].
Example before_checks:forallb(YaG YPj late)(functions guestAst)=true/\
walk YXv YPj late before_leaf Yfc YXu(fun _ _=>false)Yb4=true/\
spine_target YXv before_leaf YsV YXu Yb4=Some receipt_rows/\
(forallb(YaG YsV late)(functions guestAst)=true/\
enclosing_on_spine YsV YsV late Yb4=Some receipt_rows/\
excludes_site YsV late YsG=true/\excludes_site YsV late YAm=true) /\
excludes_site YPj late YsG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yj92(s u:S)q:code s=Yh ->reached Yb4 s q u ->YsV q=true ->q=receipt_rows.
Proof.
intros C At Mark;destruct before_checks as(_&_&_& (Closed&Where&A&B) &_).
destruct(Y3a YsV YsV late Closed _ _ Where s u q C At Mark)as(v&Path&Inside).
pose proof(YP _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(Ya2 _ _ _ _ Inside)as[(E&_)|(p&w&Edge&Next)];[exact(eq_sym E)|exfalso].
pose proof(Yfi _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(YaU _ _ Closed _ _ _ _ Cw A Next);congruence.
- pose proof(YaU _ _ Closed _ _ _ _ Cw B Next);congruence.
Qed.
Definition Yj93 f:=(Ydm f&&Yny f) &&negb(existsb(fun g=>bool_decide(f=g))(List.map strlit["state_fresh_tx";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"])).
Example before_names:forallb(fun k=>forallb(Qag.entry_ok k Yj93)(functions guestAst) &&keeps_key k Yj93 Yb4&&keeps_key k Yj93(Yi guestFn_lst_new) &&keeps_key k Yj93(Yi guestFn_encode_receipt))fixed_names=true.
Proof. vm_compute;reflexivity. Qed.
Example before_allocators:forallb(fun p=>YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p)
[Yi guestFn_lst_new;Yi guestFn_encode_receipt]=true.
Proof. vm_compute;reflexivity. Qed.
Example division_names:forallb(fun k=>forallb(Qag.entry_ok k YXK)(functions guestAst))(strlit "heap_ptr"::fixed_names)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj94(p q:prog 64)(s t:S)r k:List.In k fixed_names ->code s=Yh ->List.In p[Yb4;Yi guestFn_lst_new;Yi guestFn_encode_receipt] ->
(reached p s q t \/evaluate(p,s)=(r,t)) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C Which Run;pose proof before_names as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite andb_true_iff in A;destruct A as(((Closed&A) &B) &E).
assert(Safe:keeps_key k Yj93 p=true)by(destruct Which as[<-|[<-|[<-|[]]]];assumption).
destruct Run as[At|Run];[exact(proj2(Yal _ _ Closed p s q t C Safe At))|].
exact(Yar _ _ Closed(p,s)C Safe r t Run).
Qed.
Lemma loaded_word(u:S)e v p w:eval u(panLang.Load One e)=Some v ->eval u e=Some(ValWord p) ->memory u p=Word w ->v=ValWord w.
Proof.
intros V E M;cbn[eval]in V;rewrite E in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)in V;[rewrite M in V;injection V as<-;reflexivity|discriminate V].
Qed.
Lemma op_word(u:S)o es v:eval u(Op o es)=Some v ->exists w,v=ValWord w.
Proof.
intro V;cbn[eval]in V;destruct(extra.OPT_MMAP _ _)as[vs|]in V;[|discriminate V].
destruct(list.EVERY _ _)in V;[|discriminate V];destruct(wordLang.word_op _ _)as[w|]in V;[|discriminate V].
injection V as<-;exists w;reflexivity.
Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Scratch:Yb5 caller Yc9 Yc8 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
 
Definition Yy3(b:word 64)(len:N):=len=8/\
((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/exists h:bool,b=(rcs+n2w(16*j+(if h then 8 else 0)))%w).
Local Abbreviation Steady:=(steady O bs log Yy3).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller).
Definition Yj95:=FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals caller)(strlit "be")=Some(ValWord be0) /\
(Ya caller(strlit "sender")skey/\Key caller skey) /\Ya caller(strlit "index")(n2w j) /\
(Yj caller bo 32=Word rcs/\Steady(bo+n2w 32)%w) /\
(Yj caller be0 32=Word fee/\Steady(be0+n2w 32)%w/\Key caller fee).
Hypothesis Free:YKP O item bs arr tx msg Yy3.
Hypothesis Facts:Yj95.
Definition YHp(u:S):=Carry u/\forall k,List.In k YXv ->FLOOKUP(locals u)k=FLOOKUP(locals caller)k.
Lemma Yj96:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma Yj97 p u:reached Yb4 caller p u ->mapped u/\
forall k,List.In k fixed_names ->FLOOKUP(globals u)k=FLOOKUP(globals caller)k.
Proof.
intro At;split;[exact(path_mapped _ _ _ _ Yj96 At)|intros k I].
exact(Yj94 Yb4 p caller u None k I(proj1 Yj96)(or_introl eq_refl)(or_introl At)).
Qed.
 
Lemma sender_operand p u f args b ls rt:bool_decide(f=strlit "create_ether")=true ->sender_args args=true ->reached Yb4 caller p u ->YHp u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Good At((P&K&Sy) &Loc)Enter;split;[exact P|].
apply bool_decide_spec in Name;subst f.
destruct(Yj97 p u At)as(M&Names).
destruct Facts as(Bo&Be& (Sn&Ks) &_&_& (Fc&Fs&Kf)).
pose proof Enter as(vs&Args&_&_).
assert(Addr:exists key v2,Key u key/\vs=[ValWord key;v2]).
{ destruct args as[|e[|e2[|]]];try(exfalso;cbn in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x end;discriminate Good).
cbn[extra.OPT_MMAP]in Args;destruct(eval u e)as[v1|]eqn:E1;[|discriminate Args];destruct(eval u e2)as[v2|];[|discriminate Args].
injection Args as<-.
assert(V:v1=ValWord skey \/v1=ValWord fee).
{ unfold sender_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
- apply bool_decide_spec in Good;subst;left.
cbn[eval lookup_kvar]in E1;unfold Ya in Sn;rewrite Loc,Sn in E1 by(cbn;tauto);injection E1 as<-;reflexivity.
- right;apply andb_true_iff in Good as(G1&G2);apply bool_decide_spec in G1,G2;subst.
refine(loaded_word u _ v1(be0+n2w 32)%w fee E1(YdC u(strlit "be")be0 32 _)_).
+rewrite Names by(cbn;tauto);exact Be.
+rewrite(Sy _ Fs);exact Fc. }
destruct V as[->| ->];eexists _,v2;(split;[|reflexivity]);apply K;assumption. }
destruct Addr as(key&v2&Kk& ->);exists key;split;[exact Kk|].
destruct(Yo3 u _ _ b ls rt _ _ _ _(proj1 M)(proj1(proj2 credit_decls))Enter Args)as(_& ->).
unfold Ya;change(FLOOKUP(FEMPTY|+(strlit "addr",ValWord key)|+(strlit "amount",v2))(strlit "addr")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yj98(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YXv ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YHp s ->YHp t.
Proof.
intros D Dm B Lo(C&L);split;[|intros k I;rewrite Lo by exact I;exact(L k I)].
exact(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller s t D Dm B C).
Qed.
Lemma Yj99 a e s t:before_leaf(panLang.Store a e)=true ->reached Yb4 caller(panLang.Store a e)s ->YHp s ->evaluate(panLang.Store a e,s)=(None,t) ->exists dst w,eval s a=Some(ValWord dst) /\eval s e=Some(ValWord w) /\Yy3 dst 8.
Proof.
intros Leaf At(C&L)Run;destruct(Yj97 _ s At)as(M&Names).
destruct Facts as(Bo&_&_&Ix& (Rc&Rs) &_).
pose proof(eq_trans(Names _ ltac:(left;reflexivity))Bo)as Bu.
destruct(eval s a)as[va|]eqn:Ea.
2:{ exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run;discriminate Run. }
assert(Wa:exists dst,va=ValWord dst).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x;try discriminate Run end;eexists;reflexivity. }
destruct Wa as(dst& ->);destruct(YtR _ _ _ _ Run)as(v&Ev).
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold Yj90 in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1&G2);apply bool_decide_spec in G1;subst.
unfold Yj8z in G2;apply existsb_exists in G2 as(c&Ic&G2);apply bool_decide_spec in G2;subst.
destruct(op_word s _ _ v Ev)as(w& ->);exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|left;exists c;split;[exact Ic|]]]].
pose proof(eq_trans(eq_sym Ea)(YdC s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(YhrP caller s a e(proj1 Yj96)At Leaf)as(h& -> & ->).
assert(Member:List.In(YP5 h,YVv h)YdVV)by(destruct h;unfold YVv;cbn[YdVV List.In];auto).
destruct(YdVX caller s _ _ v(proj1 Yj96)At Member Ev)as(w& ->).
exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|right;exists h]]].
assert(Is:Ya s(strlit "index")(n2w j))by(unfold Ya;rewrite L by(cbn;tauto);exact Ix).
destruct(YhrO h s j dst Is Ea)as(bo' &rcs' &Bo' &Cell& ->).
rewrite Bu in Bo';injection Bo' as<-.
unfold Yj in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as<-;reflexivity.
Qed.
Lemma Yj9A p s t:before_leaf p=true ->reached Yb4 caller p s ->YHp s ->evaluate(p,s)=(None,t) ->YHp t.
Proof.
intros Leaf At(C&L)Run.
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
destruct(Yj99 a e s t Leaf At(conj C L)Run)as(dst&w&Ea&Ev&Reg);split.
- refine(YePX O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yy3 Free caller s t a e dst C Ea(ex_intro _ w Ev)Run _).
intros b Out ->;specialize(Out dst 8 Reg);lia.
- intros k I;rewrite(proj1(Ybl _ _ _ _ Run));exact(L k I).
Qed.
 
Lemma Yj9B(u en t:S)hp:YHp u ->Yy en=Yy u ->memaddrs en=memaddrs u ->be en=be u ->Yo u hp ->YjJ(YNp(w2n hp))t ->
(forall k,List.In k(strlit "bs"::strlit "ts"::YTW) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->memaddrs t=memaddrs en ->be t=be en ->(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a) ->YHp(set_locals(locals u)t).
Proof.
intros(C&L)D Dm B H Top Names Dt Bt Mem;split;[|exact L].
injection D as Dmem Dglob.
refine(Yj8v O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yy3 Free caller u(set_locals(locals u)t)hp C H Top _(eq_trans Dt Dm)(eq_trans Bt B)_).
- intros k I;change(FLOOKUP(globals t)k=FLOOKUP(globals u)k);rewrite Names by exact I;now rewrite Dglob.
- intros a Lo Hi _;change(memory t a=memory u a);rewrite Mem by assumption;now rewrite Dmem.
Qed.
Lemma Yj9C p u f args b ls rt v t:YXu f args=true ->YN p f args ->reached Yb4 caller p u ->YHp u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->YHp(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run;destruct(Yj97 p u At)as(M&Names);unfold YXu in Good.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
destruct(Yj8X O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt
Writer Here At Enter P key K A v t Run)as(_&Pt&Kt).
pose proof(Yj87 bs tx log msg fence first u t ls Kt)as Ku.
split;[|exact(proj2 Inv)].
exact(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl(Yj8t O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller u t(proj1 Inv)Pt Ku)).
- destruct(YYy f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
pose proof(YdKv f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)as Data.
exact(Yj98 u(set_locals(locals u)t)Data Dt Bt(fun _ _=>eq_refl)Inv). }
destruct(YSL f)eqn:Div.
{ unfold YSL in Div;apply bool_decide_spec in Div;subst f.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*.
assert(Mem:forall a,memory t a=memory u a).
{ intros a;refine(Yg3 b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
assert(Keys:forall k,List.In k(strlit "heap_ptr"::fixed_names) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k InK;pose proof division_names as G;rewrite List.forallb_forall in G;pose proof(G k InK)as Closed.
exact(Yar k YXK Closed(b,en)(proj1 M)(YAn k YXK Closed u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run). }
refine(Yj9B u en t hp Inv eq_refl eq_refl eq_refl H _ _ Dt Bt _).
- exists hp;split;[rewrite Keys by(left;reflexivity);exact H|split;[lia|exact Al]].
- intros k I;apply Keys;right;right;right;exact I.
- intros a _ _;exact(Mem a). }
assert(Which:b=Yi guestFn_lst_new/\f=strlit "lst_new" \/b=Yi guestFn_encode_receipt/\f=strlit "encode_receipt").
{ change(Yj8y f=true)in Good;unfold Yj8y in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f;[left|right];(split;[|reflexivity]).
- assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);exact(Yaj u _ _ _ _ _ _ _ _(proj1 M)Fn Look).
- assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);exact(Yaj u _ _ _ _ _ _ _ _(proj1 M)Fn Look). }
set(en:=set_locals ls(dec_clock u))in*.
assert(Top:YjJ(YNp(w2n hp))t).
{ assert(Safe:(YjY[]b&&Yhm b&&excludes_site Yl1 Ymb b)%bool=true).
{ pose proof before_allocators as X;rewrite List.forallb_forall in X;apply X;destruct Which as[(-> &_)|(-> &_)];cbn;auto. }
repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
refine(Yj8p b en t(w2n hp)_(proj1 M)A1 A2 A3 _ Run).
exists hp;split;[exact H|split;[lia|exact Al]]. }
refine(Yj9B u en t hp Inv eq_refl eq_refl eq_refl H Top _ Dt Bt _).
+intros k I;refine(Yj94 b b en t _ k(or_intror(or_intror I))(proj1 M)_(or_intror Run));destruct Which as[(-> &_)|(-> &_)];cbn;auto.
+intros a Lo Hi;destruct Which as[(-> & ->)|(-> & ->)].
*exact(YdL2 en t hp _ a M H Lim Hi Run).
*refine(YdWt en t hp _ _ _ _ M H Lim _ Run a Lo Hi).
refine(YdXC caller Yj96 en _ Scratch).
eapply reached_child;[exact At|];destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
 
Definition Yj9D(q:prog 64)(u:S):=Pk u/\forall f args b ls rt,account_writer f args=true ->YN q f args ->QJ.entry_call u f args b ls rt ->exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Lemma Yj9E:Pk caller ->YHp caller.
Proof. intro P;split;[exact(Yj8r O ws item bs pl rows n bo arr tx log buf msg fence first Yy3 caller P)|reflexivity]. Qed.
Theorem Yj9F cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->exists z t,caller_path YsV receipt_rows z Yb4 caller/\YHp z/\evaluate(receipt_rows,z)=(None,t) /\
Yy cut=Yy t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
intros P Run.
exact(Yj8x YXv before_leaf YsV YXu Yb4 caller YHp
Yj98 Yj9A Yj9C Yb4 receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(Yj9E P)Run).
Qed.
Theorem Yj9G cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->
(forall z,reached Yb4 caller receipt_rows z ->YHp z ->~stopped(fst(evaluate(receipt_rows,z))) ->forall q u,reached receipt_rows z q u ->YPj q=true ->Yj9D q u) ->forall q u,reached Yb4 caller q u ->YPj q=true ->Yj9D q u.
Proof.
intros P Run Rows q u.
destruct before_checks as(Closed&Walk&_).
refine(Yj7V YXv YPj late before_leaf Yfc YXu(fun _ _=>false)Yb4 caller YHp Yj9D(proj1 Yj96)Closed
Yj98 Yj9A Yj9C _ _ Yb4 Walk caller q u(reached_root _ _)(Yj7N _ _ _ Run)(Yj9E P)).
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;unfold Yfc in Cut;apply orb_true_iff in Cut as[Cut|Cut].
+pose proof(Yj92 caller s p(proj1 Yj96)At Cut)as ->;exact(Rows s At Inv Calm q0 t0 In0 Mark).
+destruct(Yj97 p s At)as(M&_).
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[Yj91]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya2 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer YPj late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yh)Quiet Next);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1 Inv))|].
intros f args b ls rt Name[-> ->]Enter.
exact(proj2(sender_operand _ s f args b ls rt Name0 Good At Inv Enter)).
Qed.
End Before.
End Qcps.
Module Qcpt.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qhv Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qiw Qci Qax Qbj Qbe Qqq Qtx Q1O QagO Qbo Qad QzJ QbHu Q3X Qjn Qav QbS Qkj Qeb.
Local Abbreviation get_account:=(Yi guestFn_get_account).
Local Abbreviation create:=(Yi guestFn_create_ether).
Local Abbreviation clear_account:=(Yi guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yi guestFn_acct_copy).
Import Qcpm.
 
Definition Yj9H(c:S)(a:word 64):=w2n Yz<=w2n a/\exists sp,FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n a.
Definition held(c u:S):=FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals c)(strlit "scratch_ptr") /\
forall a,Yj9H c a ->memory u a=memory c a.
Lemma Yj9I c:held c c.
Proof. split;reflexivity. Qed.
Lemma Yj9J c u a:held c u ->Yj9H c a ->Yj9H u a.
Proof. intros(E&_)(Hi&sp&P&L);split;[exact Hi|exists sp;split;[rewrite E;exact P|exact L]]. Qed.
Lemma Yj9K c u t:held c u ->held u t ->held c t.
Proof.
intros A B;split;[exact(eq_trans(proj1 B)(proj1 A))|intros a L].
exact(eq_trans(proj2 B a(Yj9J c u a A L))(proj2 A a L)).
Qed.
Lemma held_data c u t:Yy t=Yy u ->held c u ->held c t.
Proof.
intros D(E&K);split;[exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)E)|].
intros a L;exact(eq_trans(f_equal(fun d=>fst d a)D)(K a L)).
Qed.
Lemma Yj9L u ls t:held(set_locals ls(dec_clock u))t ->held u t.
Proof. exact(fun H=>H). Qed.
 
Definition Yj9M f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["acct_copy";"acct_is_empty";"alloc";"destroy_account";"destroy_storage";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_item";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";"jset";"memcpy";"memeq";
"modify_state_commit";"set_account";"sk_make";"trap_with";"u256_is_zero"]).
Example quiet_scratch_checks:forallb(Qag.entry_ok(strlit "scratch_ptr")Yj9M)(functions guestAst)=true/\
keeps_key(strlit "scratch_ptr")Yj9M commit=true/\keeps_key(strlit "scratch_ptr")Yj9M clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yj9N(p:prog 64)(s t:S)r:keeps_key(strlit "scratch_ptr")Yj9M p=true ->code s=Yh ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof. intros K C Run;exact(Yar(strlit "scratch_ptr")Yj9M(proj1 quiet_scratch_checks)(p,s)C K r t Run). Qed.
Import QVS QS1 QaB Qaw QaL QdH QbG QagQ Qaai Qais.
Section Held.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Local Abbreviation Yzx:=(Yzx start caller).
Hypothesis Digest:YhR start(strlit "empty_code_hash").
 
Hypothesis Getter:forall s key ret t,Yzx get_account s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(get_account,s)=(Some(panSem.Return ret),t) ->held s t.
Lemma Yj9O(s t:S)key ret:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P K A Run;pose proof P as((RM&Ix&Fl&Lk) &_& (J&Cap&Sk) &_);pose proof Layout as(Order&_&L1&L2&_).
split;[exact(Yj9N commit s t _(proj1(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a(Hi&_)].
assert(Kind:YoB tx key \/YiO s bs tx msg fence first key).
{ pose proof RM as(_&_&_&_&_&_&_&BT&_).
destruct K as[[L|H]|R];[left;left;lia|left;right;exact H|now right]. }
destruct(YgzS s t bs pl rows n bo arr tx log builder msg fence first ret key M RM Ix Fl Lk Order Sk L1 L2 J Cap A Kind Run)as(_&_&_&_&_&High&_);exact(High a Hi).
Qed.
Lemma Yj9P(s t:S)ret:mapped s ->Pk s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P Run;pose proof P as((RM&Ix&Fl&Lk) &_& (J&Cap&Sk) &_);pose proof Layout as(Order&_&L1&L2&_).
split;[exact(Yj9N clear_storage s t _(proj2(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a(Hi&_)].
destruct(YgzQ s t bs pl rows n bo arr tx log builder msg fence first ret M RM Ix Fl Lk Order Sk L1 L2 J Cap Run)as(_&_&_&_&High&_);exact(High a Hi).
Qed.
Local Abbreviation Copied:=Qcpm.Yj8O.
Lemma Yj9Q(s x t:S)hp top key:Yy t=Yy x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->Copied s hp top key x/\held s x ->Copied s hp top key t/\held s t.
Proof.
intros D Dm B Loc((H&Names&A1&A2) &Hx);split;[|exact(held_data s x t D Hx)].
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Mem,?Dm,?B;assumption.
Qed.
 
Lemma copy_store(s x t:S)hp top key off e size:Copied s hp top key x/\held s x ->w2n hp+56<=w2n Yz ->off+size<=56 ->
(forall v,eval x e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->evaluate(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w off)])e,x)=(None,t) ->Copied s hp top key t/\held s t.
Proof.
intros((H&Names&A1&A2) &Hx)Room Span Width Run.
pose proof(w2n_lt Yz)as Small.
assert(Dst:w2n(hp+n2w off)%w=w2n hp+off)by(rewrite Yq;[reflexivity|lia]).
destruct(YLG _ e x t None(hp+n2w off)%w size(Ybe x _ hp(n2w off)A2)ltac:(rewrite Dst;lia)Width Run)as(G&Mem).
pose proof(proj1(Ybl _ _ _ _ Run))as Lo.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&B&_).
split;[|refine(Yj9K s x t Hx _);split;[now rewrite G|intros a(Hi&_);apply Mem;unfold YlI;rewrite Dst;lia]].
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;unfold YlI;rewrite Dst;lia.
Qed.
Lemma Yj9R(s u:S)key:mapped s ->Pk s ->Ya s(strlit "addr")key ->evaluate(YY1,s)=(None,u) ->exists hp top,w2n hp+56<=w2n Yz/\Copied s hp top key u/\held s u.
Proof.
intros M P A Run;pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(proj2(Yj8E _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y3b s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
destruct(YdVq(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
exists hp,(Yab hp(n2w 56));split;[lia|split;[split;[|split;[|split]]|split]].
- constructor.
+exact Ptr.
+unfold Yo;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
+exact(Ylx hp(n2w 56)).
+lia.
+apply Other;discriminate.
+apply Other;discriminate.
+subst u;exact Dm.
+subst u;exact B.
+intros y Low;subst u;exact(Mem y(or_introl Low)).
- intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
- subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
- subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
- apply Other;discriminate.
- intros a(Hi&_);subst u;apply(Mem a);right;lia.
Qed.
Lemma Yj9S(s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->Copied s hp top key x/\held s x ->evaluate(YwT,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K((H&Names&A1&A2) &Hx)Run.
destruct(Yj82 O ws item bs pl rows n bo arr tx log buf msg fence first Layout s x hp top P H Names)as(Px&Kx).
pose proof(YSC bs tx log msg fence first s x key Kx K)as Kk.
destruct(YaD(panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])
(panLang.Return(panLang.Const(n2w 0)))x z v eq_refl Run)as(y&E&Last).
destruct(Yj8F _ _ _ _ _ E(fun B=>B))as(_&b&ls&rt&w1&y1&Enter&Evb& ->).
destruct(Yj7q x _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 Mx)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E1;discriminate E1|reflexivity]])eq_refl A1 Enter)as(-> &Ae&_).
pose proof(Yj9O _ y1 key w1(Yj7t x ls Mx)(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first x ls Px)
(Yj7s bs tx log msg fence first x ls key Kk)Ae Evb)as H1.
rewrite evaluate_eqn in Last;cbn[evaluate_body eval]in Last;destruct(_<=?_);[|discriminate Last];injection Last as _<-.
exact(Yj9K s x _ Hx(held_data x y1 _ eq_refl H1)).
Qed.
Example create_shape:create=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yd4b/\
Yd4b=Seq YY1 YV6.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yj9T:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 0)])(panLang.Const(n2w 0)))
(Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])(Var Global(strlit "empty_code_hash")))YwT).
Definition Yj9U:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq YY1 Yj9T).
Example clear_shape:clear_account=Seq(panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")])Yj9U.
Proof. vm_compute;reflexivity. Qed.
Definition create_tail:=YV6.
Example create_tail_shape:exists args,YV6=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")args(Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 8)])(Var Local(strlit "nb")))YwT).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma Yj9V(s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->w2n hp+56<=w2n Yz ->Copied s hp top key x/\held s x ->evaluate(YV6,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K Room C Run;destruct create_tail_shape as(args&Shape);rewrite Shape in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&nb&y&w&Args&Look&Add&Rest& ->).
pose proof(YSR _ _ _ _ _ x _ _ _ _ _ _ _ _ Run Args Look Add)as Wide.
rewrite(proj1 Mx)in Look.
pose proof(YbV 8(strlit "u256_add")ltac:(vm_compute;reflexivity)vs b ls rt Look _ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yh)Add)as D.
destruct(evaluate_invariants _ _ _ _ Add)as(Dm&_&B&_).
set(e:=set_var(strlit "nb")nb(set_locals(locals x)y))in*.
assert(Ce:Copied s hp top key e/\held s e).
{ refine(Yj9Q s x e hp top key D Dm B _ C).
intros k I;unfold e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;subst k;cbn in I;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(Me:mapped e)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)(proj1 Mx))|exact(eq_trans Dm(proj2 Mx))]).
destruct((fun G0=>YaD _ _ e w v G0 Rest)eq_refl)as(m&Store&Last).
assert(Cm:Copied s hp top key m/\held s m).
{ refine(copy_store s e m hp top key 8 _ 32 Ce Room ltac:(lia)_ Store).
intros w0 Ev;unfold e in Ev;cbn[eval lookup_kvar set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev.
destruct(decide _)as[_|N0]in Ev;[|contradiction(N0 eq_refl)];injection Ev as<-.
pose proof(length_flatten_eq_size_of_shape nb ltac:(rewrite Wide;reflexivity))as Size.
rewrite list.LENGTH_length in Size;rewrite Size,Wide;vm_compute;discriminate. }
pose proof(Yj9S s m w hp top key v(YQ _ _ _ _ Store Me)P K Cm Last)as Hw.
exact(held_data s w _ eq_refl Hw).
Qed.
Lemma Yj9W(s x z:S)hp top key v:mapped x ->YhR x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n Yz ->Copied s hp top key x/\held s x ->evaluate(Yj9T,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx(h&Hash)P K Room C Run;unfold Yj9T in Run.
destruct((fun G0=>YaD _ _ x z v G0 Run)eq_refl)as(y&One0&Run1).
destruct((fun G0=>YaD _ _ y z v G0 Run1)eq_refl)as(m&Two&Last).
assert(Cy:Copied s hp top key y/\held s y).
{ refine(copy_store s x y hp top key 0 _ 8 C Room ltac:(lia)_ One0);intros w0 Ev;injection Ev as<-;vm_compute;discriminate. }
assert(Cm:Copied s hp top key m/\held s m).
{ refine(copy_store s y m hp top key 48 _ 8 Cy Room ltac:(lia)_ Two);intros w0 Ev.
change(FLOOKUP(globals y)(strlit "empty_code_hash")=Some w0)in Ev.
rewrite(proj2(Ybl _ _ _ _ One0)),Hash in Ev;injection Ev as<-;vm_compute;discriminate. }
exact(Yj9S s m z hp top key v(YQ _ _ _ _ Two(YQ _ _ _ _ One0 Mx))P K Cm Last).
Qed.
 
Lemma Yj9X(tail:prog 64)(en z:S)key v:Yzx(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq YY1 tail))en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->
(forall s x w hp top rv,mapped x ->YhR x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n Yz ->Copied s hp top key x/\held s x ->evaluate(tail,x)=(Some(panSem.Return rv),w) ->held s w) ->evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq YY1 tail),en)=(Some(panSem.Return v),z) ->held en z.
Proof.
intros At P K A Tail Run;pose proof(Qcpm.Yj8L start caller M0 _ _ At)as M.
pose proof Run as Run0;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&a&y&w&Args&Look&Get&Rest& ->).
pose proof(YSR _ _ _ _ _ en _ _ _ _ _ _ _ _ Run0 Args Look Get)as Wide.
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Run0;cbn[evaluate_body]in Run0;rewrite Args,Look,Z in Run0;discriminate Run0. }
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call en(strlit "get_account")[Var Local(strlit "addr")]b ls rt)as Enter.
destruct(Yj7q en _[Var Local(strlit "addr")]b ls rt get_account key _(proj1 M)(proj2(proj2(proj2 lookup_decls)))ltac:(left;split;reflexivity)eq_refl A Enter)as(-> &Ae&_).
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(Yj7s bs tx log msg fence first en ls key K)as Ke.
assert(AtG:Yzx get_account(set_locals ls(dec_clock en))).
{ refine(Qcpm.Yj8K start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Getter _ key a y AtG Pe Ae Ke Get)as Hg.
destruct(Yj8N O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key AtG Pe Ke Ae a y Get)as(_&Py&Ky).
set(s:=set_var(strlit "a")a(set_locals(locals en)y))in*.
assert(Ms:mapped s)by exact(YQ _ _ _ _ Get M).
assert(Ps:Pk s)by exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first y s eq_refl eq_refl eq_refl Py).
assert(Ks:Key s key).
{ refine(YSC bs tx log msg fence first en s key _ K).
exact(Yj81 bs tx log msg fence first en y _(Yj87 bs tx log msg fence first en y ls Ky)). }
assert(As:Ya s(strlit "addr")key).
{ unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A]. }
destruct((fun G0=>YaD _ _ s w v G0 Rest)eq_refl)as(x&Copy&Last).
destruct(Yj9R s x key Ms Ps As Copy)as(hp&top&Room&C).
assert(Dx:YhR x(strlit "empty_code_hash")).
{ pose proof(YqU _ _ _ _ _(proj2 At)Digest)as G0.
refine(Ytt _ s x _ _ _ Copy);refine(Ytt _ _ _ _ _ _ Get);exact G0. }
pose proof(Tail s x w hp top v(YQ _ _ _ _ Copy Ms)Dx Ps Ks Room C Last)as Hw.
refine(Yj9K en y _ Hg _);exact(held_data s w _ eq_refl Hw).
Qed.
Theorem Yj9Y(en z:S)key v:Yzx create en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->evaluate(create,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite(proj1 create_shape),(proj2 create_shape);intros At P K A Run.
exact(Yj9X YV6 en z key v At P K A(fun s x w hp top rv Mx _ Ps Ks Room C R=>Yj9V s x w hp top key rv Mx Ps Ks Room C R)Run).
Qed.
Theorem Yj9Z(en z:S)key v:Yzx clear_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->evaluate(clear_account,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite clear_shape;intros At P K A Run;pose proof(Qcpm.Yj8L start caller M0 _ _ At)as M.
destruct((fun G0=>YaD _ _ en z v G0 Run)eq_refl)as(u&Destroy&Rest).
destruct(Yj8F _ _ _ _ _ Destroy(fun B=>B))as(_&b&ls&rt&w1&y1&Enter&Ev&Eu).
destruct(Y3b en _ _ b ls rt _ _ _(proj1 M)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(Yj9P _ y1 w1(Yj7t en ls M)Pe Ev)as Hd.
destruct(Yj7y O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(Yj7t en ls M)Pe w1 y1 Ev)as(_&Py&Ky).
assert(Au:Yzx Yj9U u)by(refine(Qcpm.Yj8K start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Destroy)]).
assert(Pu:Pk u)by(subst u;exact(Yj80 O ws item bs pl rows n bo arr tx log buf msg fence first y1 _ Py)).
assert(Ku:Key u key).
{ refine(YSC bs tx log msg fence first en u key _ K);subst u.
exact(Yj81 bs tx log msg fence first en y1 _(Yj87 bs tx log msg fence first en y1 ls Ky)). }
assert(Hu:held en u)by(subst u;exact(held_data en y1 _ eq_refl Hd)).
refine(Yj9K en u z Hu _).
exact(Yj9X Yj9T u z key v Au Pu Ku ltac:(subst u;exact A)(fun s x w hp top rv Mx G Ps Ks Room C R=>Yj9W s x w hp top key rv Mx G Ps Ks Room C R)Rest).
Qed.
End Held.
 
Section Lookup.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Theorem Yj9a input ctxt initial k caller(s t:S)key ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
mapped start ->YhR start(strlit "scratch_ptr") ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yzx start caller get_account s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->held s t.
Proof.
intros D start M0 Ptr U Saved At P A K Run Time;pose proof(proj2 At)as Source.
destruct(YqU _ _ _ _ _ Source Ptr)as(sp&Sp).
pose proof P as((RM&Ix&Fl&Lk) &_).
split.
- rewrite Sp;exact(YKR s t sp ret(path_mapped _ _ _ _ M0 Source)Sp Run).
- intros a(Hi&sp0&Sp0&Low);rewrite Sp in Sp0;injection Sp0 as<-.
refine(YIW input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Source RM key _ A Sp Low Hi U Saved Run Time).
destruct(Yj6m bs tx msg fence first s key K)as[H|(High&Fit)].
+right;exact(proj1(Yj6o O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)).
+left;left;exact(conj(proj1 Ix)(conj High Fit)).
Qed.
End Lookup.
 
Example held_word_declarations:forallb(fun key=>declared_word key false guestAst)[strlit "scratch_ptr";strlit "empty_code_hash"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yj9b input ctxt s0 k key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->List.In key[strlit "scratch_ptr";strlit "empty_code_hash"] ->YhR(set_clock k s0)key.
Proof.
intros D I;change(YhR s0 key);refine(Y1A key guestAst _ s0 false _ D _);[discriminate|].
pose proof held_word_declarations as X;rewrite List.forallb_forall in X;exact(X key I).
Qed.
End Qcpt.
Module Qcpu.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaC QbI Qad QaP QaDh Qwa QQp QOV QnO Qa5 QaL QY Qae.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX QOg Qf7 QRb QsU QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QQ8 QVg Qlk.
Import QPt Qds QcX Qax.
Import Q0d Qah Qbw Q17 QLv QZH QX9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition YpM(a:word 64):=w2n Yz<=w2n a.
Lemma Yj9c(a dst:word 64):YpM a ->w2n dst<w2n Yz ->a<>dst.
Proof. unfold YpM;intros H L Eq;subst a;lia. Qed.
Theorem Yj9d {F}(s t:state 64 F)hp rv a:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->YpM a ->memory t a=memory s a.
Proof.
intros C Heap Limit Run High.
rewrite fresh_list_syntax in Run.
destruct(Ybic _ _ _ _ _ _ _ C Run)as(header&bytes&mid&last&Base&Room&Top1&Mem&Code&G&Arg&Tail& ->).
unfold Yo in Heap;rewrite Heap in Base;injection Base as<-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as<-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ybic _ _ _ _ one last rv Code Tail)as(data&size&filled&done_&Pointer&Space&Top&Mem2&_&G2&Sizes&Stores& ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as<-.
set(data:=Yab hp(n2w 24))in*.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in*.
assert(Cap:exists cap,Ya s(strlit "cap")cap).
{ cbn[Ybie extra.OPT_MMAP eval]in Sizes.
unfold one in Sizes;cbn[set_var set_locals locals]in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;try discriminate Sizes;exists v;exact K. }
destruct Cap as(cap&Cap).
assert(V:Ya two(strlit "l")hp/\Ya two(strlit "p")data/\Ya two(strlit "cap")cap).
{ unfold two,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L&P&K).
change(evaluate(YcN2,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(YaAT two two done_ _ _ _ _ rv eq_refl(YcN3 two hp data cap L P K)Stores)as(_&_&W).
change(memory done_ a=memory s a);rewrite W.
assert(Off:forall off,off<24 ->a<>(hp+n2w off)%w).
{ intros off Lt;apply Yj9c;[exact High|rewrite Yq by(pose proof(w2n_lt data);lia);lia]. }
cbn[written_value].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 16 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 8 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 0 ltac:(lia)Eq)|].
change(memory filled a=memory s a);rewrite Mem2;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
 
Theorem Yj9e {F}(s z t:state 64 F)l P key e rv value a:mapped s ->YB4 s l P ->evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YpM a ->memory t a=memory s a.
Proof.
intros M(hp&data&n&cap&Heap& (B&Len&K) &Pos&Size&Header& (End&Limit) &_)Run writer Val Write High.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Protected:YcMq s l YpM).
{ apply(YdWK s l data hp n cap YpM M Heap Limit Fit Size B Len K).
- intros Spare b A[Eq|Eq];revert Eq;(apply Yj9c;[exact A|]).
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span b A[(off&In&Eq)|(_&Over)].
+revert Eq;apply Yj9c;[exact A|].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold YpM in A;lia. }
destruct(Protected z rv Run)as(slot& -> &Other).
destruct(Other a High)as(Away&Before).
destruct(YbK writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
rewrite(Keep a Away);exact Before.
Qed.
Theorem Yj9f {F}(s t:state 64 F)bo l P a:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YB4 s l P ->evaluate(YvK,s)=(None,t) ->YpM a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run High.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y0h false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIk _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtR _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdVj false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf s _ _ _(YdC s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya9(strlit "bo")(YQ8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(Yj9e s z mid l P(YIh false)(Y6b false)rv w a M Live Call Val Store High)as After.
destruct(YcY _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
Theorem Yj9g {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YB4 s l P ->evaluate(YsG,s)=(None,t) ->forall a,YpM a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YB4 u l P/\forall a,YpM a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2(proj2 Final)))).
refine(Ybn2 I _ YvK eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Bu&Su&V&Old)E;destruct(YfFI u z bo l P Mu Bu Su V E)as(New&Kept).
split;[exact(YQ _ _ _ _ E Mu)|split].
+rewrite(Yar _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")Yny YvK=true)_ _ E);exact Bu.
+split;[split|split].
*rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 Su).
*unfold Yj;rewrite Kept by exact Cell;exact(proj2 Su).
*exact New.
*intros a A;rewrite(Yj9f u z bo l P a Mu Bu Su V E A);exact(Old a A).
Qed.
 
Lemma Yj9h {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->eval s g<>Some(ValWord(n2w 0)) ->evaluate(body,dec_clock s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Inv].
assert(Ne:eval s g<>Some(ValWord(n2w 0))).
{ rewrite G;intro Eq;injection Eq as ->;cbn in On;discriminate On. }
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfT body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _ Inv Ne B)Run).
Qed.
 
Theorem Yj9i {F}(s t:state 64 F)data n:mapped s ->Ya s(strlit "stable_lp")data ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "nl")n ->w2n data+8*w2n n<=w2n Yz ->evaluate(YdLM,s)=(None,t) ->forall a,YpM a ->memory t a=memory s a.
Proof.
intros M Ptr Zero Count Fit Run.
set(I:=fun u:state 64 F=>mapped u/\(exists i,Ya u(strlit "stable_lp")data/\Ya u(strlit "i")(n2w i) /\i<=w2n n) /\
Ya u(strlit "nl")n/\forall a,YpM a ->memory u a=memory s a).
assert(Init:I s)by(split;[exact M|split;[exists 0;split;[exact Ptr|split;[exact Zero|lia]]|split;[exact Count|reflexivity]]]).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
assert(Small:w2n Yz<dimword 64)by apply w2n_lt.
refine(Yj9h I _ YdLL eq_refl(fun u H=>H)_ s t Init Run).
intros u z(Mu& (i&Pu&Iu&Le) &Nu&Old)Guard E.
assert(Lt:i<w2n n).
{ destruct(N.eq_dec i(w2n n))as[Eq|Ne];[exfalso|lia].
apply Guard;cbn[eval];rewrite Iu,Nu;cbn[ValWord word_cmp].
rewrite Eq,n2w_w2n;destruct(n<n)%w eqn:Q;[exfalso;exact(WORD_LESS_REFL n Q)|reflexivity]. }
change(I(dec_clock u))with(I u)in*;destruct(Ya3 _ _ _ _ E)as(mid&Put&Step);destruct(YcY _ _ _ _ Step)as(v&Next& ->).
destruct(YtR _ _ _ _ Put)as(w&Val);destruct(Yg4 _ _ _ Val)as[w0 ->].
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Im:Ya mid(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact Iu).
assert(v=ValWord(n2w(i+1)))as ->.
{ pose proof(Ybe mid(strlit "i")(n2w i)(n2w 1)Im)as Ev.
change(eval mid(increment(strlit "i")(n2w 1))=Some v)in Next;rewrite Ev in Next;injection Next as<-.
now rewrite word_add_n2w. }
split;[exact(YQ _ _ _ _ E Mu)|split;[|split]].
- exists(i+1);split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Pu]|split;[apply YaS|lia]].
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Nu].
- intros a A;change(memory mid a=memory s a);rewrite<-(Old a A).
refine(proj2(proj2(YbK(dec_clock u)mid _ _(data+n2w(i*8))%w w0(YdLO(dec_clock u)_ data i Pu Iu)Val Put))a _).
apply Yj9c;[exact A|rewrite Yq by lia;lia].
Qed.
End Qcpu.
Module Qcpv.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI QPU Qa84 Q7q.
Lemma Yj9j {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YbEE,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=9+w2n len/\w2n dst+k<=YbHE dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdH s t(w2n dst)k.
Proof.
intros M D Len Fit E;pose proof(proj1 M)as C;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yi guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDo entry mid dst len h C Base Nn ltac:(lia)Header)as(width&Small& -> &G&Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaD YbEF _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound)by exact(YQ _ entry _ _ Header M).
destruct(YbHF bound u dst len width Mb Db Hb Nb(proj2 Small)Fit Copy)as(End&L&G' &Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Yl7 u last _ _ _ V Ret)as(-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.
Theorem Yj9k {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YMC,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=9+w2n len/\w2n dst+k<=YbHE dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdH s t(w2n dst)k.
Proof.
intros M D Len Fit E;eapply(YbEI s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R&G&Mem);exists 1;split;[lia|split;[unfold YbHE;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u)by(split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(Yj9j u t dst len ret Mu Du Nu Fit Run)as(k&Lo&Hi&R&Gu&Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite<-Mem;exact(Outside a H)]]]].
Qed.
Import Qag2.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qag2 QaD3.
Lemma Yj9l {F} (s u:state 64 F)dest src size p:mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->evaluate(YNk(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHE p/\
globals u=globals s/\YdH s u(w2n p)bytes/\
(exists n,eval s size=Some(ValWord n) /\bytes<=9+w2n n) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]eqn:SizeRead in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yj9k entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(proj1 Lo)|split;[exact Bound|split;[exact G|split;[exact Mem|split;[exists n;exact(conj SizeRead(proj2 Lo))|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Import Qag1 Qa86 Qa88.
Lemma Yj9m {F}(s u:state 64 F)a b dst endp:mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->evaluate(YNk(strlit "rlp_finish_list")[a;b],s)=(None,u) ->exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\
globals u=globals s/\YdH s u(w2n dst)(w2n endp-w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yi guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUD entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbH6(n2w n))as Size.
exists(Ykv(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;destruct Low;[left|right];lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qcpv.
Module Qcpw.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
 
Definition YvE {F}(s:state 64 F)data i:=Yaa(memory s)data(i*8).
Definition Yj9n {F}(s:state 64 F)data i:=let row:=YvE s data i in
64+w2n(Yaa(memory s)row 16)*33+w2n(Yaa(memory s)row 32).
Definition Yj9o {F}(s:state 64 F)data n:=n<=4294967296/\forall i,i<n ->let row:=YvE s data i in
w2n(Yaa(memory s)row 16)<=1048576/\w2n(Yaa(memory s)row 32)<=1073741824.
Fixpoint row_prefix {F}(s:state 64 F)data(n:nat):N:=match n with|O=>16|S i=>row_prefix s data i+Yj9n s data(N.of_nat i)end.
Definition YOR {F}(s:state 64 F)data(n:N):=row_prefix s data(N.to_nat n).
Lemma Yj9p {F}(s:state 64 F)data i:YOR s data(i+1)=YOR s data i+Yj9n s data i.
Proof.
unfold YOR;rewrite N.add_1_r,N2Nat.inj_succ;cbn[row_prefix];now rewrite N2Nat.id.
Qed.
Lemma Yj9q {F}(s:state 64 F)data n:Yj9o s data n ->forall i,i<=n ->YOR s data i<=16+i*1108344896/\YOR s data i+400<dimword 64.
Proof.
intros(L&Rows).
assert(B:forall i,i<=n ->YOR s data i<=16+i*1108344896).
{ intro i;induction i as[|i Step]using N.peano_ind.
- intros;change(16<=16);lia.
- intro I;rewrite<-N.add_1_r,Yj9p.
specialize(Step ltac:(lia));specialize(Rows i ltac:(lia)).
unfold Yj9n;cbv zeta in*;lia. }
intros i I;specialize(B i I);split;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qcpw.
Module Qcpx.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Definition Yj9r:=match first_loop(Yi guestFn_logs_encoded_bound)with Some(_,p)=>p|None=>Skip end.
Definition Yj9s:exp 64:=Op asm.Add[loc "p";Panop Mul[loc "i";panLang.Const(n2w 8)]].
Lemma Yj9t {F}(s:state 64 F)data i v:Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->eval s(panLang.Load One Yj9s)=Some v ->v=ValWord(YvE s data i).
Proof.
intros P I V;unfold YvE,Yaa.
refine(Qb8t.loaded_word _ _ _ _ _ _(Qby.loaded_word _ _)V).
change(eval s(loc "p")=Some(ValWord data))in P.
change(eval s(loc "i")=Some(ValWord(n2w i)))in I.
unfold Yj9s;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(data+(n2w i*n2w 8+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.
Lemma Yj9u {F}(s:state 64 F)row off v:Ya s(strlit "log")row ->eval s(YdUQ off)=Some v ->v=ValWord(Yaa(memory s)row off).
Proof.
intros H E;unfold Yaa.
exact(Qb8t.loaded_word _ _ _ _ _(Ybe s _ _(n2w off)H)(Qby.loaded_word _ _)E).
Qed.
Definition Yj9v:=Op asm.Add[loc "total";panLang.Const(n2w 64);Panop Mul[YdUQ 16;panLang.Const(n2w 33)];YdUQ 32].
Lemma Yj9w {F}(s:state 64 F)row x v:Ya s(strlit "log")row ->Ya s(strlit "total")(n2w x) ->eval s Yj9v=Some v ->v=ValWord(n2w(x+64+w2n(Yaa(memory s)row 16)*33+w2n(Yaa(memory s)row 32))).
Proof.
intros L H E.
change(eval s(loc "total")=Some(ValWord(n2w x)))in H.
assert(A:exists a b,eval s(YdUQ 16)=Some a/\eval s(YdUQ 32)=Some b).
{ unfold Yj9v in E;cbn[eval extra.OPT_MMAP]in E;rewrite H in E.
destruct(eval s(YdUQ 16))as[[[a]| | ]|]eqn:X;try discriminate E;destruct(eval s(YdUQ 32))eqn:Y;try discriminate E;eauto. }
destruct A as(a&b&X&Y).
rewrite(Yj9u _ _ _ _ L X)in X;rewrite(Yj9u _ _ _ _ L Y)in Y.
assert(T:eval s Yj9v=Some(ValWord(n2w(x+64+w2n(Yaa(memory s)row 16)*33+w2n(Yaa(memory s)row 32))))).
{ apply YaQc;[exact H|reflexivity| |rewrite n2w_w2n;exact Y].
rewrite<-word_mul_n2w,n2w_w2n;cbn[eval extra.OPT_MMAP];rewrite X;reflexivity. }
rewrite T in E;now injection E.
Qed.
Lemma Yj9x {F}(s t:state 64 F)data n i x:Ya s(strlit "p")data ->Ya s(strlit "n")n ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "total")(n2w x) ->evaluate(Yj9r,s)=(None,t) ->memory t=memory s/\Ya t(strlit "p")data/\Ya t(strlit "n")n/\
Ya t(strlit "i")(n2w(i+1)) /\Ya t(strlit "total")(n2w(x+Yj9n s data i)).
Proof.
intros P Nn I T E.
destruct(YdV _ _ _ _ _ _ E)as(v&u&Read&Run& ->).
rewrite(Yj9t s data i _ P I Read)in Run.
destruct(Ya3 _ _ _ _ Run)as(z&A&B).
destruct(QaFn.assigned_value _ _ _ _ A)as(y&Y& ->).
set(r:=YvE s data i)in*;set(a:=set_var(strlit "log")(ValWord r)s)in*.
assert(L:Ya a(strlit "log")r)by(unfold a;at_words).
assert(H:Ya a(strlit "total")(n2w x))by(unfold a;at_words).
pose proof(Yj9w a _ x y L H Y)as Ey.
subst y.
destruct(QaFn.assigned_value _ _ _ _ B)as(q&Q& ->).
lazymatch type of Q with eval ?b _=_=>set(d:=b)in*end.
assert(J:Ya d(strlit "i")(n2w i))by(unfold d,a;at_words).
change(eval d(increment(strlit "i")(n2w 1))=Some q)in Q.
rewrite(Ybe _ _ _ _ J),word_add_n2w in Q;injection Q as<-.
unfold Yj9n;fold r;cbv zeta.
rewrite !N.add_assoc.
split;[reflexivity|].
repeat split;unfold Ya;rewrite YelE by discriminate;unfold d,a;cbn[set_var locals memory];try rewrite !FLOOKUP_UPDATE;try reflexivity;try assumption.
Qed.
End Qcpx.
Module Qcpy.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpx QrI Qir QfN.
Definition budget_loop:=While(Cmp asm.Less(loc "i")(loc "n"))Yj9r.
Lemma Yj9y {F}(orig s t:state 64 F)data n i:Yj9o orig data n ->i<=n ->memory s=memory orig ->Ya s(strlit "p")data ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "total")(n2w(YOR orig data i)) ->evaluate(budget_loop,s)=(None,t) ->Ya t(strlit "total")(n2w(YOR orig data n)).
Proof.
intros Bounds;pose proof(proj1 Bounds)as Lim.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->Le Mem P Nn I Tot Run.
pose proof(Yeko s(loc "i")(loc "n")(n2w i)(n2w n)I Nn)as G.
rewrite Yekm in G by lia.
unfold budget_loop in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj9r,dec_clock s))as[[r|]u]eqn:B in Run.
+pose proof(YfT Yj9r eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
destruct(Yj9x(dec_clock s)u data(n2w n)i(YOR orig data i)P Nn I Tot B)as(M&Pu&Nu&J&T).
refine(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(eq_trans M Mem)Pu Nu J _ Run).
rewrite Yj9p;unfold Yj9n,YvE in T|-*;change(memory(dec_clock s))with(memory s)in T;rewrite Mem in T;exact T.
- assert(i=n)by lia;subst i;injection Run as<-;exact Tot.
Qed.
Definition Ynl {F}(s:state 64 F)logs:=w2n(Yaa(memory s)logs 8).
Definition YoI {F}(s:state 64 F)logs:=Yaa(memory s)logs 0.
Definition receipt_budget {F}(s:state 64 F)logs:=YOR s(YoI s logs)(Ynl s logs).
Theorem Yj9z {F}(s t:state 64 F)logs val:Ya s(strlit "logs")logs ->Yj9o s(YoI s logs)(Ynl s logs) ->evaluate(Yi guestFn_logs_encoded_bound,s)=(Some(panSem.Return val),t) ->val=ValWord(n2w(receipt_budget s logs)) /\receipt_budget s logs+400<dimword 64.
Proof.
intros L Limits Run.
split;[|exact(proj2(Yj9q _ _ _ Limits _(N.le_refl _)))].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&Nread&Run1& ->).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe s _ _(n2w 8)L)(Qby.loaded_word _ _)Nread)as NE.
change(n=ValWord(Yaa(memory s)logs 8))in NE;subst n.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Pread&Run2& ->).
lazymatch type of Pread with eval ?st _=_=>set(u:=st)in*end.
assert(Lu:Ya u(strlit "logs")logs)by(unfold u;at_words).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 0)Lu)(Qby.loaded_word _ _)Pread)as PE.
change(p=ValWord(YoI s logs))in PE;subst p.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(total&z2&T&Run3& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&I&Run4& ->).
injection T as<-;injection I as<-.
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq budget_loop(panLang.Return(loc "total")),head)=(Some(panSem.Return val),z3))in Run4.
destruct(Ydv budget_loop _ head z3 val(fun a b w E=>YfT budget_loop eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Nn:Ya head(strlit "n")(n2w(Ynl s logs)))by(unfold Ynl;rewrite n2w_w2n;unfold head,u;at_words).
pose proof(Yj9y s head v _ _ 0 Limits(N.le_0_l _)eq_refl
ltac:(unfold head;at_words)Nn ltac:(unfold head;at_words)ltac:(unfold head;at_words)Loop)as Q.
pose proof(YeNo _ _ _ _ Tail)as R.
change(eval v(loc "total")=Some(ValWord(n2w(receipt_budget s logs))))in Q.
rewrite R in Q;now injection Q.
Qed.
End Qcpy.
Module Qcpz.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpv Qcpx Qbb.
Theorem YjA0 {F}(s t:state 64 F)row topics endp item len i:mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->Ya s(strlit "log")item ->Ya s(strlit "i")(n2w i) ->Yaa(memory s)item 32=len ->
(w2n(item+n2w 32)%w+8<=w2n row \/w2n endp<=w2n(item+n2w 32)%w) ->w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp+128<dimword 64 ->evaluate(YdUT,s)=(None,t) ->exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=w2n endp+9+w2n len/\
globals t=globals s/\YdH s t(w2n row)(w2n endp+9+w2n len-w2n row) /\
Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Q T E L I Field Apart R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya3 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(Yj9m s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdUP "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yq;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya3 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya3 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Finish M).
destruct(Yj9l b c(loc "r")(YdUQ 24)(YdUQ 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C& (count&Read&Limit) &Lc).
assert(Lb:Ya b(strlit "log")item)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
pose proof(Yj9u b item 32 _ Lb Read)as Len.
unfold Yaa in Len,Field;change(memory b)with(memory a)in Len.
rewrite A in Len by(destruct Apart;[left|right];lia).
rewrite Field in Len;injection Len as ->.
unfold YbHE in Bound.
unfold YbHE in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUP "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yq;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya3 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya3 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(Yj9m d e(loc "q")(loc "r")row pc(YQ _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdUP "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcY _ _ _ _ Inc4)as(z&ReadI& ->).
assert(Ie:Ya e(strlit "i")(n2w i)).
{ unfold Ya;rewrite Le by discriminate;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact I. }
lazymatch type of ReadI with eval ?y _=_=>assert(Iy:Ya y(strlit "i")(n2w i))by at_words end.
rewrite(Ybe _ _ _ _ Iy),word_add_n2w in ReadI;injection ReadI as<-.
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
split;[|at_words].
intros addr Low;change(memory e addr=memory s addr).
rewrite Keep by(destruct Low;[left|right];lia);change(memory c addr=memory s addr).
rewrite C by(destruct Low;[left|right];lia);apply A;destruct Low;[left|right];lia.
Qed.
End Qcpz.
Module Qcq0.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpx QrI Qir QfN.
Import Qag4 Qbb.
Theorem YjA1 {F} g body n(I:N->state 64 F->Prop):ordinary_with_bytes body=true ->
(forall j s,j<=n ->I j s ->eval s g=Some(ValWord(if j<?n then n2w 1 else n2w 0))) ->
(forall j s,j<=n ->I j s ->I j(dec_clock s)) ->
(forall j s t,j<n ->I j s ->evaluate(body,s)=(None,t) ->I(j+1)t) ->forall s t,I 0 s ->evaluate(While g body,s)=(None,t) ->I n t.
Proof.
intros Safe Guard Tick Step s t.
generalize(N.le_0_l n);generalize 0 as i.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Le Is Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Guard i s Le Is)in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
+pose proof(YfT body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl(i+1)ltac:(lia)(Step i _ _ L(Tick i s Le Is)B)Run).
- assert(i=n)by lia;subst i;injection Run as<-;exact Is.
Qed.
Definition YjA2 {F}(start s:state 64 F)base j:=mapped s/\Ya s(strlit "j")(n2w j) /\
(exists p,Ya s(strlit "t")p/\w2n p=base+j*33) /\
globals s=globals start/\YdH start s base(j*33) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YjA3 {F}(start s u:state 64 F)base j:base+(j+1)*33+128<dimword 64 ->YjA2 start s base j ->evaluate(topic_step,s)=(None,u) ->YjA2 start u base(j+1).
Proof.
intros Fit(M&J& (p&P&Bound) &G&Mem&Local)Run.
destruct(Ya3 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya3 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdUG s x(loc "t")YdUI 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcY _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(YcY _ _ _ _ Inc)as(z&Z& ->).
assert(Jx:Ya x(strlit "j")(n2w j))by(unfold Ya;rewrite Kept by discriminate;exact J).
lazymatch type of Z with eval ?y _=_=>assert(Jy:Ya y(strlit "j")(n2w j))by at_words end.
rewrite(Ybe _ _ _ _ Jy),word_add_n2w in Z;injection Z as<-.
split;[exact(YQ _ _ _ _ Run M)|split;[at_words|split]].
- exists(p+n2w 33)%w;split;[at_words|rewrite Yq by lia;lia].
- split;[exact(eq_trans Gx G)|split].
+intros a A;change(memory x a=memory start a);rewrite Writes by(destruct A;[left|right];lia).
apply Mem;destruct A;[left|right];lia.
+intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YjA4 {F}(s t:state 64 F)p n:mapped s ->Ya s(strlit "t")p ->Ya s(strlit "nt")(n2w n) ->Ya s(strlit "j")(n2w 0) ->n<=1048576 ->w2n p+n*33+128<dimword 64 ->evaluate(While YdUK topic_step,s)=(None,t) ->YjA2 s t(w2n p)n.
Proof.
intros M P Nt J Lim Fit.
refine(YjA1 YdUK topic_step n(fun i u=>YjA2 s u(w2n p)i)eq_refl _ _ _ s t _).
- intros i u Le(_&I&_&_&_&Local).
assert(Nu:Ya u(strlit "nt")(n2w n))by(unfold Ya;rewrite Local by discriminate;exact Nt).
unfold YdUK;rewrite(Yeko u(loc "j")(loc "nt")(n2w i)(n2w n)I Nu),Yekm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply YjA3;lia.
- split;[exact M|split;[exact J|split;[exists p;split;[exact P|lia]|]]].
split;[reflexivity|split;[intros a _;reflexivity|intros;reflexivity]].
Qed.
End Qcq0.
Module Qcq1.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpv Qcpx Qbb.
Import Qcpz Qcq0.
Definition Y3z(lo hi:N)(a:word 64):=w2n a+8<=lo \/hi<=w2n a.
Theorem YjA5 {F}(s t:state 64 F)q data i:mapped s ->Ya s(strlit "q")q ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->let item:=YvE s data i in let size:=Yj9n s data i in
w2n q+size<=heapEnd ->w2n(Yaa(memory s)item 16)<=1048576 ->Y3z(w2n q)(w2n q+size)(item+n2w 16)%w ->Y3z(w2n q)(w2n q+size)(item+n2w 32)%w ->evaluate(YdUH,s)=(None,t) ->exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=w2n q+size/\
globals t=globals s/\YdH s t(w2n q)size/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Q P I item size Max Nt A16 A32 Run.
unfold Y3z in A16,A32.
set(top:=Yaa(memory s)item 16)in*;set(len:=Yaa(memory s)item 32)in*.
assert(Size:size=64+w2n top*33+w2n len)by reflexivity.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdV _ _ _ _ _ _ Run)as(logval&z&ReadLog&Run1& ->).
assert(Logval:logval=ValWord item)by exact(Yj9t s data i _ P I ReadLog).
destruct(YdV _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybe _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yq;lia).
destruct(Yhf _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";YdUQ 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(YdUQ 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfl entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya3 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdUP "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yq;lia).
destruct(YdV _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(YdV _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybe _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(YdV _ _ _ _ _ _ Decl3)as(nt&z4&ReadNt&Decl4& ->).
destruct(YdV _ _ _ _ _ _ Decl4)as(j&z5&ReadJ&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdUK topic_step)YdUT,head)=(None,z5))in Both.
destruct(Ya3 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yq;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YQ _ _ _ _ Call M).
assert(Lf:Ya f(strlit "log")item)by(unfold f,e,d,c,b,u;rewrite Logval;at_words).
pose proof(Yj9u f item 16 nt Lf ReadNt)as TN.
unfold Yaa in TN;change(memory f)with(memory mid)in TN.
change(YdH s mid(w2n r)21)in W.
rewrite W in TN by(destruct A16;[left|right];lia).
change(nt=ValWord top)in TN.
assert(Nh:Ya head(strlit "nt")(n2w(w2n top)))by(unfold head;rewrite n2w_w2n,TN;at_words).
assert(Jh:Ya head(strlit "j")(n2w 0))by(unfold head;injection ReadJ as<-;at_words).
destruct(YjA4 head v ptr(w2n top)Mh Hp Nh Jh Nt ltac:(lia)Loop)as(Mv&_& (endp&End&Interval) &Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
assert(Lv:Ya v(strlit "log")item)by(unfold Ya;rewrite Local by discriminate;unfold head;at_words).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Local by discriminate;unfold head,f,e,d,c,b,u;at_words).
assert(Field:Yaa(memory v)item 32=len).
{ unfold Yaa;rewrite Mem by(destruct A32;[left|right];lia).
change(memory head)with(memory mid);rewrite W by(destruct A32;[left|right];lia);reflexivity. }
destruct(YjA0 v z5 q ts endp item len i Mv Qv Tv End Lv Iv Field
ltac:(destruct A32;[left|right];lia)ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old&Iz).
exists next;split;[repeat(apply YcI;[discriminate|]);exact Result|split;[lia|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
split;[|repeat(apply YcI;[discriminate|]);exact Iz].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by(destruct Low;[left|right];lia).
change(memory mid a=memory s a);apply W;destruct Low;[left|right];lia.
Qed.
End Qcq1.
Module Qcq2.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpv Qcpx Qbb.
Import Qcpz Qcq0.
Import Qcq1 Qcpy Qaga.
Lemma YjA6 {F}(s:state 64 F)data i n:i<=n ->YOR s data i<=YOR s data n.
Proof.
revert i;induction n as[|n IH]using N.peano_ind.
- intros i Le;assert(i=0)by lia;subst;lia.
- intros i Le;destruct(N.eq_dec i(N.succ n))as[->|H];[lia|].
specialize(IH i ltac:(lia));rewrite<-N.add_1_r,Yj9p;lia.
Qed.
Definition YjA7 {F}(s:state 64 F)data n lo hi:=forall i,i<n ->let row:=YvE s data i in
Y3z lo hi(data+n2w(i*8))%w/\
Y3z lo hi(row+n2w 16)%w/\Y3z lo hi(row+n2w 32)%w.
Definition row_progress {F}(orig:state 64 F)data n base i(s:state 64 F):=mapped s/\Ya s(strlit "p")data/\Ya s(strlit "n")(n2w n) /\
Ya s(strlit "i")(n2w i) /\globals s=globals orig/\
YdH orig s base(YOR orig data i) /\
exists p,Ya s(strlit "q")p/\base+9<=w2n p<=base+YOR orig data i.
Lemma YjA8 {F}(orig s t:state 64 F)data n base i:Yj9o orig data n ->base+YOR orig data n<=heapEnd ->YjA7 orig data n base(base+YOR orig data n) ->i<n ->row_progress orig data n base i s ->evaluate(YdUH,s)=(None,t) ->row_progress orig data n base(i+1)t.
Proof.
intros Limits Room Sources L(M&P&Nn&I&G&Old&q&Q&Bound)Run.
destruct(Sources i L)as(Arr&A&B);unfold Y3z in Arr,A,B.
pose proof(YjA6 orig data(i+1)n ltac:(lia))as Max;rewrite Yj9p in Max.
assert(R:YvE s data i=YvE orig data i).
{ unfold YvE,Yaa;rewrite Old by lia;reflexivity. }
assert(Keep:forall off,off=16 \/off=32 ->Yaa(memory s)(YvE s data i)off=Yaa(memory orig)(YvE orig data i)off).
{ intros off[->| ->];rewrite R;unfold Yaa at 1 2;rewrite Old by lia;reflexivity. }
assert(Size:Yj9n s data i=Yj9n orig data i).
{ unfold Yj9n;rewrite(Keep 16(or_introl eq_refl)),(Keep 32(or_intror eq_refl));reflexivity. }
destruct(YjA5 s t q data i M Q P I ltac:(lia)ltac:(rewrite(Keep 16(or_introl eq_refl));exact(proj1(proj2 Limits i L)))ltac:(unfold Y3z;rewrite R;lia)ltac:(unfold Y3z;rewrite R;lia)Run)as(next&Next&Span&Gt&W&J).
split;[exact(YQ _ _ _ _ Run M)|].
split;[unfold Ya;rewrite(Ybi(strlit "p")YdUH eq_refl _ _ _ Run Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybi(strlit "n")YdUH eq_refl _ _ _ Run Logic.I);exact Nn|].
split;[exact J|split;[exact(eq_trans Gt G)|]].
rewrite Yj9p;split;[|exists next;split;[exact Next|lia]].
intros addr H;rewrite W by lia;apply Old;lia.
Qed.
Theorem YjA9 {F}(orig s t:state 64 F)data n base:Yj9o orig data n ->base+YOR orig data n<=heapEnd ->YjA7 orig data n base(base+YOR orig data n) ->row_progress orig data n base 0 s ->evaluate(YdWU,s)=(None,t) ->row_progress orig data n base n t.
Proof.
intros Limits Room Sources.
refine(YjA1(Cmp asm.Less(loc "i")(loc "n"))YdUH n(row_progress orig data n base)eq_refl _ _ _ s t).
- intros i u Le(_&_&Nn&I&_);pose proof(proj1 Limits).
rewrite(Yeko u(loc "i")(loc "n")(n2w i)(n2w n)I Nn),Yekm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply(YjA8 orig u v data n base i Limits Room Sources L).
Qed.
End Qcq2.
Module Qcq3.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpv Qcpx Qbb.
Import Qcpz Qcq0.
Import Qcq1 Qcpy Qaga.
Import Qcq2.
Theorem YjAA {F}(s t:state 64 F)dst logs ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "logs")logs ->Yj9o s(YoI s logs)(Ynl s logs) ->w2n dst+receipt_budget s logs<=heapEnd ->YjA7 s(YoI s logs)(Ynl s logs)(w2n dst)(w2n dst+receipt_budget s logs) ->evaluate(Yi guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->exists size,1<=size<=receipt_budget s logs/\ret=ValWord(n2w size) /\globals t=globals s/\
YdH s t(w2n dst)(receipt_budget s logs).
Proof.
intros M D L Limits Room Sources Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&Nread&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Pread&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybe _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&Iread&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdWU YdWX,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(Ydv YdWU YdWX head z3 ret(fun a b w E=>YfT YdWU eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yq;lia).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe s _ _(n2w 8)L)(Qby.loaded_word _ _)Nread)as NE.
change(n=ValWord(Yaa(memory s)logs 8))in NE.
lazymatch type of Pread with eval ?st _=_=>set(u0:=st)in*end.
assert(Lu:Ya u0(strlit "logs")logs)by(unfold u0;at_words).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u0 _ _(n2w 0)Lu)(Qby.loaded_word _ _)Pread)as PE.
change(p=ValWord(YoI s logs))in PE.
assert(Init:row_progress s(YoI s logs)(Ynl s logs)(w2n dst)0 head).
{ split;[exact M|split;[unfold head,u;rewrite PE;at_words|]].
split;[unfold Ynl;rewrite n2w_w2n;unfold head,u,u0;rewrite NE;at_words|].
split;[unfold head;injection Iread as<-;at_words|].
split;[reflexivity|split;[intros a _;reflexivity|exists base;split;[exact Q|]]].
change(w2n dst+9<=w2n base<=w2n dst+16);lia. }
destruct(YjA9 s head v _ _ _ Limits Room Sources Init Loop)as(Mv&_&_&_&Gv&Mem&endp&E&Bound).
change(w2n dst+9<=w2n endp<=w2n dst+receipt_budget s logs)in Bound.
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybi(strlit "dst")YdWU eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yi guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUD entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=Ykv(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbH6(n2w payload));exists size;split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(destruct Low;[left|right];lia);exact(Mem addr Low).
Qed.
End Qcq3.
Module Qcq4.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qby QY Qjn.
Import Qcpw QaFn Qb8t Qa2A QU.
Import Qcpv Qcpx Qbb.
Import Qcpz Qcq0.
Import Qcq1 Qcpy Qaga.
Import Qcq2.
Definition YD4 {F}(s:state 64 F)logs(safe:word 64 ->Prop):=safe(logs+n2w 0)%w/\safe(logs+n2w 8)%w/\
Yj9o s(YoI s logs)(Ynl s logs) /\
forall i,i<Ynl s logs ->let data:=YoI s logs in let row:=YvE s data i in
safe(data+n2w(i*8))%w/\safe(row+n2w 16)%w/\safe(row+n2w 32)%w.
Lemma YjAB {F}(s:state 64 F)logs safe lo hi:YD4 s logs safe ->(forall a,safe a ->Y3z lo hi a) ->YjA7 s(YoI s logs)(Ynl s logs)lo hi.
Proof.
intros(_&_&_&Rows)Free i L;specialize(Rows i L);cbn zeta in*;intuition.
Qed.
Lemma Y1L {F}(s t:state 64 F)logs safe:YD4 s logs safe ->(forall a,safe a ->memory t a=memory s a) ->YD4 t logs safe/\receipt_budget t logs=receipt_budget s logs.
Proof.
intros(D&C&(Nmax&Limits)&Rows)Keep.
assert(Data:YoI t logs=YoI s logs).
{ unfold YoI,Yaa;rewrite Keep by exact D;reflexivity. }
assert(Count:Ynl t logs=Ynl s logs).
{ unfold Ynl,Yaa;rewrite Keep by exact C;reflexivity. }
set(p:=YoI s logs)in*.
set(n:=Ynl s logs)in*.
assert(Row:forall i,i<n ->YvE t p i=YvE s p i).
{ intros i L;unfold YvE,Yaa;rewrite Keep by exact(proj1(Rows i L));reflexivity. }
assert(Fields:forall i,i<n ->forall k,k=16 \/k=32 ->Yaa(memory t)(YvE s p i)k=Yaa(memory s)(YvE s p i)k).
{ intros i L k K;destruct(Rows i L)as(_&X&Y);unfold Yaa;destruct K as[-> | ->];rewrite Keep by assumption;reflexivity. }
unfold YD4,receipt_budget;rewrite Data,Count;split.
- split;[exact D|];split;[exact C|];split.
+split;[exact Nmax|];intros i L;cbn zeta;rewrite Row by exact L.
rewrite(Fields i L 16),(Fields i L 32)by auto;apply Limits;exact L.
+intros i L;cbn zeta;rewrite Row by exact L;exact(Rows i L).
- assert(B:forall i,i<=n ->YOR t p i=YOR s p i).
{ intro i;induction i as[|i IH]using N.peano_ind;intro L;[reflexivity|].
rewrite<-N.add_1_r,!Yj9p,IH by lia.
assert(L0:i<n)by lia;unfold Yj9n;rewrite Row by lia.
rewrite(Fields i L0 16),(Fields i L0 32)by auto;reflexivity. }
apply B;lia.
Qed.
Import Qcq3 Qagb QdS Qri.
Lemma YjAC {F}(s t:state 64 F)p logs:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "logs")logs ->Yj9o s(YoI s logs)(Ynl s logs) ->w2n p+receipt_budget s logs<=heapEnd ->YjA7 s(YoI s logs)(Ynl s logs)(w2n p)(w2n p+receipt_budget s logs) ->evaluate(YdWc,s)=(None,t) ->exists size,Ya t(strlit "w")(n2w size) /\1<=size<=receipt_budget s logs/\globals t=globals s/\YdH s t(w2n p)(receipt_budget s logs) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Logs Lim Fit Free Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;change(eval s(loc "logs")=Some(ValWord logs))in Logs;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yi guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:receipt_budget entry logs=receipt_budget s logs).
{ unfold receipt_budget,YOR;change(row_prefix entry(YoI s logs) (N.to_nat(Ynl s logs))=row_prefix s(YoI s logs) (N.to_nat(Ynl s logs))).
generalize(N.to_nat(Ynl s logs));intro i;induction i;[reflexivity|cbn[row_prefix];rewrite IHi;reflexivity]. }
pose proof(YjAA entry z p logs val M D L Lim)as E;rewrite B in E.
destruct(E Fit Free Run)as(k&Lo& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact G|split;[exact W|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qcq4.
Module Qcq5.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak Qaga QdS Qri Qagb Qagc Qcpv Qcpy Qcq4 Qcq1 Qcq2.
Lemma YjAD {F} g val yes no(s t:state 64 F)buf ret:Ya s(strlit "start")(buf+n2w 1)%w ->evaluate(Seq(If g(Seq(StoreByte YdWZ val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdH s t(w2n buf)1.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb90 _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdWZ=Some(ValWord buf))by(unfold YdWZ;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YEV _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|exact W].
- destruct(Ya3 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Theorem YjAE {F}(s t:state 64 F)buf p g yes no ret logs cap(safe:word 64 ->Prop):mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->Ya s(strlit "logs")logs ->YD4 s logs safe ->(forall a,safe a ->Y3z(w2n buf)cap a) ->w2n buf+receipt_budget s logs+400<=cap ->cap<=heapEnd ->evaluate(YdWe g yes no,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n buf)(cap-w2n buf).
Proof.
intros M S P Low Fit L Layout Protect Room Cap Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaD YdWb _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(Yj9l s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A& (len&Read&Size) &La).
change(Some(ValWord(n2w 256:word 64))=Some(ValWord len))in Read;injection Read as<-.
change(n<=265)in Size.
unfold YbHE in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdUP "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yq;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaD YdWc _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Bloom M).
assert(Lb:Ya b(strlit "logs")logs)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
destruct(Y1L s b logs _ Layout ltac:(intros addr Free;apply Protect in Free;unfold Y3z in Free;apply A;lia))as(LayoutB&EqB).
pose proof(YjAB b logs _(w2n pb)(w2n pb+receipt_budget b logs)LayoutB
ltac:(intros addr Free;apply Protect in Free;unfold Y3z in*;lia))as Sources.
destruct(YjAC b c pb logs Ma B Lb(proj1(proj2(proj2 LayoutB)))ltac:(lia)Sources Logs)as(k&Wc&K&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUP "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yq;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
destruct(YaD(YdUR "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(Yj9m d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YQ _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
destruct(YjAD _ _ _ _ e t buf ret Se Tag)as(_&W).
intros addr Away;rewrite W,Keep by lia;change(memory c addr=memory s addr).
rewrite C by lia;apply A;lia.
Qed.
End Qcq5.
Module Qcq6.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qag8 Qam3 Qbb.
Lemma YjAF {F}(s:state 64 F)e bit:eval s(Op asm.And[e;Const(n2w 2047)])=Some bit ->exists w,bit=ValWord w/\w2n w<=2047.
Proof.
cbn[eval OPT_MMAP];destruct(eval s e)as[[[v]| | ]|];try discriminate.
intro E;change(Some(ValWord(n2w(N.land(w2n v)(N.ones 11))))=Some bit)in E.
rewrite N.land_ones in E;injection E as<-;eexists;split;[reflexivity|].
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;pose proof(N.mod_lt(w2n v)(2^11)ltac:(discriminate));change(2^11)with 2048 in*;lia).
pose proof(N.mod_lt(w2n v)2048 ltac:(discriminate));change(2^11)with 2048;lia.
Qed.
Lemma YjAG {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(YdUW,s)=(None,t) ->Ya t(strlit "bloom")bloom/\YdH s t(w2n bloom)256.
Proof.
intros B Fit Run.
destruct(YdV _ _ _ _ _ _ Run)as(bit&z&Bit&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(index&z1&Idx&Run2& ->).
destruct(YdV _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct(YjAF _ _ _ Bit)as(x& -> &Small).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Idx;rewrite FLOOKUP_UPDATE in Idx.
change(Some(ValWord(n2w 2047-x)%w)=Some index)in Idx;injection Idx as<-.
injection Shift as<-.
set(w:=(n2w 2047-x)%w).
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=255).
{ unfold offset;rewrite w2n_lsr;change(w2n w/8<=255).
unfold w;rewrite Ydne by exact Small.
change(w2n(n2w 2047:word 64))with 2047;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdV _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya3 _ _ _ _ Stage)as(a&Store&Advance);destruct(YcY _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;lia).
destruct(YEV _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply YcI;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;destruct Low;[left|right];lia.
Qed.
Theorem YjAH {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(While YdUX YdUW,s)=(None,t) ->YdH s t(w2n bloom)256.
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\YdH s t(w2n bloom)256).
{ refine(Ybn2(fun u=>Ya u(strlit "bloom")bloom/\YdH s u(w2n bloom)256)YdUX YdUW eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YjAG u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End Qcq6.
Module Qcq7.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qcq6 Qag9 QagA Qnh.
Lemma YjAI {F}(s t:state 64 F)st pad front dst n:mapped s ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YdUa,s)=(None,t) ->forall a,w2n front<=w2n a ->w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybmn entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(YiE a(memory entry a)))end.
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YjAJ {F}(s t:state 64 F)hp bloom st pad front n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(Yi guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->forall a,w2n front<=w2n a ->w2n Yz<=w2n a ->w2n bloom+256<=w2n a ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc55 _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact Heap).
destruct(Ycce b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaD YdUa _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YjAI c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yz);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybi(strlit "bloom")YdUa eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(Ydv(While YdUX YdUW)_ head z ret(fun a b w E=>YfT(While YdUX YdUW)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaD Yc4w _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YQ _ _ _ _ Hash Mc)as Mu;pose proof(YQ _ head _ _ Loop Mu)as Mv.
pose proof(Yc4y v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YjAH head v bloom Bh Cap Loop a(or_intror Older));change(memory u a=memory s a);rewrite W,Mem by lia;exact(f_equal(fun x=>fst x a)Data).
Qed.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yz.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n Yz<=w2n addr.
Hypothesis Olow:w2n out+256<=w2n addr.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yo s hp/\
Yb5 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcQ s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply YcI;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdV _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya3 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(Ybn2 bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcY _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YQ _ _ _ _ Call M)as Mt.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yi guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdUe entry z hp val M H Hi Run)|split;[exact(YdUf entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YjAJ entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yi guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yi guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YjAK {F}(s t:state 64 F)hp out st pad front ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "out")out ->w2n out<=heapEnd ->evaluate(Yi guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n Yz<=w2n addr ->w2n out+256<=w2n addr ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaD(YFt(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ydv bloom_rows _ head z2 ret(fun a b w E=>YfT bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yo head hp)by(change(Yo u hp);unfold Yo;rewrite G;exact H).
assert(Sh:Yb5 head st pad front)by(change(Yb5 u st pad front);unfold Yb5;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;right;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qcq7.
Module Qcq8.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Definition Ysl(front buf a:word 64):=w2n front<=w2n a/\ Y3z(w2n buf)(w2n Yz)a.
Lemma YjAL {F}(s t:state 64 F)hp buf p st pad front g y no ret logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->evaluate(YdWh g y no,s)=(Some(panSem.Return ret),t) ->forall addr,Ysl front buf addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Start P Older Lo Bound Logs Data Budget Run.
destruct(Ycce s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaD YdWg _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb5 b st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Call Mb).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_&Exit).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;assert(Lb:Ya b(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
rewrite Lb in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(Keep:forall a,Ysl front buf a ->memory u a=memory s a).
{ intros a(High&Free);rewrite Exit;change(memory z a=memory s a).
transitivity(memory entry a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Free as[Low|Hi].
- exact(YdUg entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia)).
- exact(YjAK entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High Hi ltac:(lia)). }
destruct(Y1L s u logs _ Data Keep)as(DataU&Eq).
pose proof(YjAE u fin buf p g y no ret logs(w2n Yz)_ Mu
ltac:(rewrite Exit;exact Sb)ltac:(rewrite Exit;exact Pb)Lo Bound ltac:(rewrite Exit;exact Lb)DataU(fun a K=>proj2 K)ltac:(lia)Cap Tail)as Frame.
intros a Safe;rewrite Last,Frame;[apply Keep;exact Safe|destruct Safe as(_&Free);unfold Y3z in Free;lia].
Qed.
End Qcq8.
Module Qcq9.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb.
Import Qcq8 Qage Qcq4 Qcpy Qcq1.
Lemma YjAM {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->evaluate(YdWk g,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\YdH s t(w2n p)1.
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdWj n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\YdH s t(w2n p)1).
{ intros n E;destruct(Ya3 _ _ _ _ E)as(u&Put&SetW);destruct(YcY _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YEV(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|exact W]]. }
rewrite evaluate_eqn in Run;cbn[YdWk evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Theorem YjAN {F}(s t:state 64 F)buf hp st pad front guard g yes no ret logs:mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->forall a,Ysl front buf a ->memory t a=memory s a.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Ydv(YdWk guard)_ _ _ _(fun a b w E=>YfT(YdWk guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YjAM s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUP "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaD(YNk(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(YZk(loc "cumulative_gas"),v)=(None,y))by(exact(YdWm _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEK v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybi(strlit "start")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybi(strlit "logs")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Ysl front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3z in Free;rewrite Area by lia;apply W;lia. }
destruct(Y1L s y logs _ Data Keep)as(DataY&Eq).
pose proof(YjAL y t hp buf _ st pad front g yes no ret logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Ly DataY ltac:(lia)Scope)as Frame.
intros a Safe;rewrite(Frame a Safe);apply Keep;exact Safe.
Qed.
End Qcq9.
Module QcqA.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Import QUI Qcq9 Qcq4 Qcpy Qcq8 Qcq1.
Theorem YjAO {F}(s t:state 64 F)hp st pad front ret logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front hp) ->evaluate(Yi guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->forall addr,Ysl front hp addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yi guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y1L s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(Yj9z entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdWo=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdWo;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Ycce b last(strlit "buf")YdWo _(receipt_budget s logs+400)hp ret Mb Hb Fit Small Sz Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybe _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybe _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdWp "succeeded")(YdWp "tx_type")YdWq YdWr,head)=(Some(panSem.Return ret),z2))in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Ysl front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1L s head logs _ Rows Keep)as(Rh&Eqh).
pose proof(YjAN head z2 hp _ st pad front _ _ _ _ ret logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields)as Frame.
intros addr Safe;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr Safe);exact(Keep addr Safe).
Qed.
End QcqA.
Module QcqB.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Import QUI Qcq9 Qcq4 Qcpy Qcq8 Qcq1.
Import QcqA Qag.
Definition receipt_callee f:=List.existsb(fun g=>bool_decide(f=g))(List.map strlit["add_to_bloom";"alloc";"encode_logs";"encode_receipt";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Lemma YjAP:List.forallb(Qag.entry_ok(strlit "scratch_ptr")receipt_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjAQ {F}(s t:state 64 F)hp st pad front ret logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->w2n front<=w2n Yz ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front hp) ->evaluate(Yi guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") /\
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit S Low L Rows Run;split.
- exact(Yar _ _ YjAP(Yi guestFn_encode_receipt,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Hi;apply(YjAO s t hp st pad front ret logs M H Fit S L Rows Run a).
split;[lia|right;exact Hi].
Qed.
End QcqB.
Module QcqC.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Definition YjAR f:=outside_transaction f&&negb(bool_decide(f=strlit "encode_receipt")).
Definition YjAS(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "logs")
|_=>false end.
Definition Y7W:prog 64:=Eval vm_compute in
match enclosing_on_spine YjAS YdWu YjAR Yb4 with|Some q=>q|None=>Skip end.
Lemma YjAT:enclosing_on_spine YjAS YdWu YjAR Yb4=Some Y7W.
Proof. vm_compute;reflexivity. Qed.
Lemma YjAU:List.forallb(YaG YdWu YjAR)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yb4 Y7W.
Theorem YjAV {F}(s en:state 64 F):mapped s ->reached Yb4 s(Yi guestFn_encode_receipt)en ->exists u,caller_path YjAS Y7W u Yb4 s/\
reached Y7W u(Yi guestFn_encode_receipt)en.
Proof.
intros M R;exact(Y3a _ _ _ YjAU _ _ YjAT
s en _(proj1 M)R encoder_entry_marked).
Qed.
End QcqC.
Module QcqD.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg.
Definition YjAW(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition YjAX:prog 64:=Eval vm_compute in
match enclosing_on_spine YjAW YdWu YjAR Y7W with|Some q=>q|None=>Skip end.
Lemma YjAY:enclosing_on_spine YjAW YdWu YjAR Y7W=Some YjAX.
Proof. vm_compute;reflexivity. Qed.
Definition YjAZ:list(exp 64):=match YjAX with DecCall _ _ _ a _=>a|_=>[]end.
Definition YjAa:prog 64:=match YjAX with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YjAb:YjAX=DecCall(strlit "rc")(Comb[One;One])(strlit "encode_receipt")YjAZ YjAa.
Proof. reflexivity. Qed.
Lemma YjAc:excludes_site YdWu YjAR YjAa=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjAd {F}(s en:state 64 F):code s=Yh ->reached(Yi guestFn_encode_receipt)s(Yi guestFn_encode_receipt)en ->s=en.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(Yfi _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site YdWu YjAR q=true).
{ change(child_run(DecCall(strlit "bound")One(strlit "logs_encoded_bound")[Var Local(strlit "logs")]
(match Yi guestFn_encode_receipt with DecCall _ _ _ _ b=>b|_=>Skip end))s q u)in Edge.
inversion Edge;subst.
- eapply(Yer _ _ YjAU);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaU _ _ YjAU _ _ _ _ Cu Ex Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.
Lemma YjAe {F}(s en:state 64 F):code s=Yh ->reached YjAX s(Yi guestFn_encode_receipt)en ->exists ls rt,QJ.entry_call s(strlit "encode_receipt")YjAZ(Yi guestFn_encode_receipt)ls rt/\
en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite YjAb in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Yfi _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YjAd;assumption].
- pose proof(YaU _ _ YjAU _ _ _ _ Cu YjAc Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.
Theorem YjAf {F}(s en:state 64 F):mapped s ->reached Yb4 s(Yi guestFn_encode_receipt)en ->exists u v ls rt,caller_path YjAS Y7W u Yb4 s/\
caller_path YjAW YjAX v Y7W u/\
QJ.entry_call v(strlit "encode_receipt")YjAZ(Yi guestFn_encode_receipt)ls rt/\
en=set_locals ls(dec_clock v).
Proof.
intros M R;destruct(YjAV s en M R)as(u&U&Rest).
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(Y3a _ _ _ YjAU _ _ YjAY
u en _ Cu Rest encoder_entry_marked)as(v&V&Tail).
pose proof(YP _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
destruct(YjAe v en Cv Tail)as(ls&rt&E&Eq).
exists u,v,ls,rt;auto.
Qed.
Lemma YjAg {F}(s:state 64 F)logs ls rt:code s=Yh ->Ya s(strlit "logs")logs ->QJ.entry_call s(strlit "encode_receipt")YjAZ(Yi guestFn_encode_receipt)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "logs")logs.
Proof.
intros C Logs(vs&Args&Look&_).
change(OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w 0)]);Var Local(strlit "succeeded");panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 16)]);Var Local(strlit "logs")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "logs"))=Some(ValWord logs))in Logs;rewrite Logs in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)in Args;[|discriminate Args]end.
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QcqD.
Module QcqE.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Definition YjAh:exp 64:=Cmp asm.Equal(Var Local(strlit "logs"))(Const(n2w 0)).
Definition YjAi:prog 64:=panLang.Call(Some(Some(Local,strlit "logs"),None))(strlit "lst_new")[Const(n2w 8);Const(n2w 1)].
Definition YjAj:exp 64:=Cmp asm.NotEqual(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 32)]))(Const(n2w 0)).
Lemma YjAk:Y7W=Dec(strlit "logs")One(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 16)]))
(Seq(If YjAh YjAi Skip)
(Dec(strlit "succeeded")One(Const(n2w 1))
(Seq(If YjAj(Assign Local(strlit "succeeded")(Const(n2w 0)))Skip)YjAX))).
Proof. reflexivity. Qed.
Lemma YjAl {F}(s t:state 64 F)logs:Ya s(strlit "logs")logs ->logs<>n2w 0 ->evaluate(If YjAh YjAi Skip,s)=(None,t) ->s=t.
Proof.
intros L Nonzero Run.
assert(Ne:bool_decide(logs=n2w 0)=false)by(destruct(bool_decide(logs=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(G:eval s YjAh=Some(ValWord(n2w 0)))by(unfold YjAh;cbn[eval];rewrite L;cbn[ValWord asm.word_cmp];rewrite Ne;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;now injection Run.
Qed.
Lemma YjAm {F}(s v:state 64 F)out logs:Ya s(strlit "out")out ->Yj s out 16=panSem.Word logs ->logs<>n2w 0 ->caller_path YjAW YjAX v Y7W s ->Ya v(strlit "logs")logs/\ memory v=memory s/\globals v=globals s.
Proof.
intros Out Slot Nz Path;rewrite YjAk in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qb8t.loaded_word s _ _ _ _(Ybe s _ out(n2w 16)Out)Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
pose proof(YjAl(set_var(strlit "logs")(ValWord logs)s)a logs ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Nz Test)as<-.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(YSE _ _ _ _ Last eq_refl)as ->.
destruct(Yb4a _ _ _ _ _ Status)as[Yes|No].
- destruct(YcY _ _ _ _ Yes)as(z&_&->).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
- rewrite evaluate_eqn in No;injection No as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
Qed.
End QcqE.
Module QcqF.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Import QUI Qcq9 Qcq4 Qcpy Qcq8 Qcq1.
Import Qcpw Qby QY Qf7 Qap Qzg.
 
Definition YjAn {F}(s:state 64 F)logs(a:word 64):=a=(logs+n2w 0)%w \/a=(logs+n2w 8)%w \/exists i,i<Ynl s logs/\
let data:=YoI s logs in let row:=YvE s data i in
a=(data+n2w(i*8))%w \/a=(row+n2w 16)%w \/a=(row+n2w 32)%w.
Lemma YjAo {F}(s:state 64 F)logs safe(next:word 64->Prop):YD4 s logs safe ->(forall a,YjAn s logs a ->safe a ->next a) ->YD4 s logs next.
Proof.
intros(D&C&Limits&Rows)Step.
split;[apply Step;[left;reflexivity|exact D]|].
split;[apply Step;[right;left;reflexivity|exact C]|].
split;[exact Limits|].
intros i L;specialize(Rows i L);cbn zeta in*.
split;[|split];apply Step;[right;right;exists i;auto|tauto|right;right;exists i;auto|tauto|right;right;exists i;auto|tauto].
Qed.
Theorem YjAp {F}(s t:state 64 F)logs front hp top:YD4 s logs(Ysl front hp) ->w2n hp<=w2n top ->
(forall a,YjAn s logs a ->memory t a=memory s a) ->YD4 t logs(Ysl front top) /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros Layout Grow Keep.
assert(Both:YD4 s logs(fun a=>YjAn s logs a/\Ysl front top a)).
{ apply(YjAo s logs _ _ Layout);intros a D(Low&Free);split;[exact D|].
unfold Ysl,Y3z in*;lia. }
destruct(Y1L s t logs _ Both(fun a K=>Keep a(proj1 K)))as(Next&Eq).
split;[apply(YjAo t logs _ _ Next);intros a _ K;exact(proj2 K)|exact Eq].
Qed.
End QcqF.
Module QcqG.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Definition YjAq {F}(en:state 64 F):=forall hp,Yo en hp ->w2n hp<=w2n Yz ->exists logs,Ya en(strlit "logs")logs/\YD4 en logs(Ysl YG hp).
End QcqG.
Module QcqH.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QcqF QcqG Qcpy.
Definition YjAr {F}(s:state 64 F)out logs(base:word 64):=forall u,caller_path YjAS Y7W u Yb4 s ->Ya u(strlit "out")out/\Yj u out 16=panSem.Word logs/\
(exists hp,Yo u hp/\w2n base<=w2n hp<=w2n Yz) /\
forall a,YjAn s logs a ->memory u a=memory s a.
Theorem YjAs {F}(s:state 64 F)out logs base:mapped s ->Yb5 s Yc9 Yc8 YG ->logs<>n2w 0 ->YD4 s logs(Ysl YG base) ->YjAr s out logs base ->forall en rv t,reached Yb4 s(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n Yz<=w2n a ->memory t a=memory en a.
Proof.
intros M Layout Nz Data Carry en rv t At Run.
pose proof(YdXC s M en At Layout)as Actual.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YjAf s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(YjAm u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(YP _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")logs)by(rewrite Eq;exact(YjAg v logs ls rt Cv L Enter)).
assert(He:Yo en hp)by(unfold Yo;rewrite Eq;change(Yo v hp);unfold Yo;rewrite G;exact Hp).
assert(Ke:forall a,YjAn s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(YjAp s en logs _ _ hp Data Low Ke)as(Rows&_).
assert(Small:w2n YG<=w2n Yz)by(vm_compute;discriminate).
exact(YjAQ en t hp _ _ _ rv logs Me He Hi Actual Small Le Rows Run).
Qed.
End QcqH.
Module QcqI.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk QRb Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QcqF QcqG Qcpy.
Import QcqH QaO.
Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=if mark p then true else match p with|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q|Seq a b=>framed k a&&preserves_to mark k b|_=>false end.
Lemma path_local {F} mark target(t:state 64 F)p s k:caller_path mark target t p s ->preserves_to mark k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybi k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Lemma YjAt:preserves_to YjAS(strlit "out")Yb4=true/\
List.forallb(YaG YjAS QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YjAu {F}(s:state 64 F)out logs(a:word 64):=a=(out+n2w 16)%w \/YjAn s logs a.
End QcqI.
Module QcqJ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qah Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP QagL Qagf QcV Qbe Qwa QagN Qagh Qbu QdN QA0 QaG Qak Qgy QCm.
Import Qac QAt QcqC QcqI QCE Qb0e.
Definition YjAv p:=counter_store p||arithmetic_read_only YYy p.
Definition YjAw f:=YYy f||YSL f||bool_decide(f=strlit "create_ether").
Lemma YjAx:List.forallb(YefO YjAv YjAw)(spine_pieces YjAS Yb4)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Context {F:Type}(s:state 64 F)(bo a:word 64).
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Apart:forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w.
Definition YjAy(u:state 64 F):=memory u a=memory s a.
Lemma YjAz(x y:state 64 F):Yy y=Yy x ->YjAy x ->YjAy y.
Proof. intros Eq;unfold YjAy;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YjB0 p:counter_store p=true ->Yd0 Yb4 s YjAy p.
Proof.
intros K u r v At Live W _.
destruct(YdX4 p K)as(n&o0&l0& -> &In).
pose proof(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold YjAy in*;rewrite<-Live.
pose proof(YdC u(strlit "bo")bo n Name)as A;unfold Yfs in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yxh u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbK _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
exact(Apart n In).
Qed.
Lemma YjB1 p f args:YSL f=true ->YcF Yb4 s YjAy p f args.
Proof.
intros Div;unfold YSL in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YP _ _(proj1 M)_ _ At)as Cu.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold YjAy in*;rewrite<-Live.
refine(Yg3 b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YjB2:
(forall p args,List.In p(YefQ YjAv YjAS Yb4) ->YN p(strlit "create_ether")args ->YcF Yb4 s YjAy p(strlit "create_ether")args) ->forall u,caller_path YjAS Y7W u Yb4 s ->memory u a=memory s a.
Proof.
intros Create u Path.
assert(Frame:forall x y,Yl y=Yl x ->YjAy x ->YjAy y).
{ intros x y Eq;unfold YjAy;rewrite(f_equal(@memory _ _)Eq:memory y=memory x);auto. }
refine(QCE.YeaV Yb4 s YjAy Frame YjAS Y7W u _ _ Path(reached_root _ _)_ eq_refl).
refine(YefR _ _ _ YjAz _ _ _ _ YjAx _ _).
- intros p In Leaf;unfold YjAv in Leaf;destruct(counter_store p)eqn:K;[exact(YjB0 p K)|].
cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(Ydq _ YdKv p Leaf w v r(YP _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YjAz w v Data Live).
- intros p f args In Allow Here;unfold YjAw in Allow.
destruct(YYy f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YP _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdKv f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YjAz _ v Data Live). }
destruct(YSL f)eqn:Dv;[exact(YjB1 p f args Dv)|].
cbn[orb]in Allow;apply bool_decide_spec in Allow;subst f;exact(Create p args In Here).
Qed.
End Before.
End QcqJ.
