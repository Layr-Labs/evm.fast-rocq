From Candidate Require Import ProofBatch0074 ProofBatch0070 ProofBatch0069 ProofBatch0056 ProofBatch0053 ProofBatch0047 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0051 ProofBatch0054 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0006 ProofBatch0003 ProofBatch0024 ProofBatch0046 ProofBatch0029 ProofBatch0075 ProofBatch0059 ProofBatch0021 ProofBatch0018 ProofBatch0067 ProofBatch0055 ProofBatch0037 ProofBatch0073 ProofBatch0060 ProofBatch0052 ProofBatch0022 ProofBatch0026 ProofBatch0076 ProofBatch0049 ProofBatch0023 ProofBatch0035 ProofBatch0065 ProofBatch0072 ProofBatch0020 ProofBatch0042 ProofBatch0095 ProofBatch0117 ProofBatch0045 ProofBatch0014 ProofBatch0087 ProofBatch0077 ProofBatch0091 ProofBatch0032 ProofBatch0036 ProofBatch0041 ProofBatch0025 ProofBatch0038 ProofBatch0010 ProofBatch0088 ProofBatch0081 ProofBatch0078 ProofBatch0057 ProofBatch0028 ProofBatch0004 ProofBatch0009 ProofBatch0005 ProofBatch0061 ProofBatch0050 ProofBatch0043 ProofBatch0064 ProofBatch0085 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0079 ProofBatch0106 ProofBatch0058 ProofBatch0063 ProofBatch0066 ProofBatch0082 ProofBatch0090 ProofBatch0084 ProofBatch0089 ProofBatch0062 ProofBatch0083 ProofBatch0017 ProofBatch0019 ProofBatch0092 ProofBatch0080 ProofBatch0086 ProofBatch0116 ProofBatch0101 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcFo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas Qab QU Qad Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QKy Qbk QT.
Import QaM QxE ProtectedGlobal Qak QFu.
Import QET Qh5 Qfv Qb30 Qbt.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qaaz QbXr QyJ Qby QXD Qb3N QcF5 Qb2o QcFe Qb3E Qb3G.
Theorem YhlA input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out(Ysh balance)s -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->regions key 24 ->aligned 3 key ->Yem6 live s tx key ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(Ysh balance)s Ywk mid/\ evaluate(Ywk,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcQ bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ Yem6 live mid tx key/\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Own AlignKey Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Ysh balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(PhaseZ:Yem6 live z tx key).
{ destruct live.
- pose proof Layout as((hp&os&fs&Ptr&A&Hi&_) &_).
destruct(Yekn en z value key hp(fun _=>True) (path_mapped _ _ _ _ Ms Enter)Name Ptr A Hi(Yelz en tx key(fun _=>True)Phase)Get)as(_&Words&_).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
pose proof Layout as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
apply(Yem7 en z bs pl rows n bo arr tx log buf regions hp key true Layout Ptr Own AlignKey ltac:(change(FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));congruence)Dom Byte(fun x Top=>Words x Logic.I Top)Phase).
- exact(Yhkw input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name(or_introl Phase)Get ltac:(lia)). }
assert(Amount:YgOW b balance).
{ intros Bal x X;apply(YgOZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YhkU _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y3N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+exact(Yem7 b mid bs pl rows n bo arr tx log buf regions h key live Lz Hp Own AlignKey ltac:(rewrite G,FLOOKUP_UPDATE;reflexivity)Dm Be Old PhaseZ).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YelT bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcFo.
Module QcFp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qby QXD QbYG Qu4 QcFn Qb3G Qb3E Qb3B QcFo.
Theorem YhlB input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage live(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->regions key 24 ->aligned 3 key ->w2n tx<=w2n key ->Yem6 live s tx key ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y8N t tx key.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Own AlignKey KeyLow Phase Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhlA input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key live regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Own AlignKey Phase Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&PhaseM&A& (copied&V) &Root).
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(YwG input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
assert(Status:YFn mid tx key \/Y8N mid tx key)by(destruct live;[right|left];exact PhaseM).
pose proof(Yhl9 bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Own AlignKey KeyLow Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))Status A V Commit)as Present.
change(Y8N(Yj t)tx key);rewrite Exit;exact Present.
Qed.
End QcFp.
Module QcFq.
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
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC QET Qh5 Q9g Q65 QWQ Qbl Q8p QaU.
Import extra.
Import Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3K Qb34 QKG Qby QbYG Qdr QcFC Qb3O QLV QrH QeS Qc0 QXD Qb3J QcFD QRR Qb3G QcFi QcFp Qb3B.
Definition YhlC(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "set_account_balance")|_=>false end.
Definition YhlD:=Seq(YBA(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")])(Seq Skip YeH).
Local Abbreviation cut:= (before_mark YhlC YqS).
Local Definition allowed f:=bool_decide(f=strlit "increment_nonce") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Example balance_cut:first_before YhlC Yfk YqS=Some YhlD/\ spine_slot YhlC(strlit "sender")YqS=true/\ checked_frame_control YRz allowed cut=true/\(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true/\ allcalls(strlit "increment_nonce")cut=[[Var Local(strlit "sender")]].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhlE input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path YhlC YhlD e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YFn s tx key ->inv e/\exists live,Yem6 live e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
set(watch:=fun v:state 64 HostMemory.HostMemory=>exists live,Yem6 live v tx key).
assert(Own:regions key 24)by(right;auto).
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YBE _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAg _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|destruct Wu as(live&Phase);exists live;change(Yem6 live(Yj v)tx key);rewrite Fr;exact Phase]. split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YiH tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y63 YhlC YqS s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:f=strlit "increment_nonce" ->pair z).
{ intros ->;pose proof(Ygi _ _ _ _ _ _ At Here)as Actual;rewrite(proj2(proj2(proj2(proj2 balance_cut))))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YjI _ _ _ _ _(proj1(proj2(proj2(proj2 balance_cut))))At);exact Sender).
destruct(sender_edit_entry false u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_returning_sender_edit input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Inner Bo(proj1(Names _ _ Inner))SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_);split;[exact(conj Lz(conj Cz(conj Sl Root)))|].
destruct Wu as(live&Phase);exists true.
refine(YhlB input ctxt s0 k out price en z lower false val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Own AlignKey KeyLo Phase Exec ltac:(lia)).
intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[N|Bl].
+apply bool_decide_spec in N;exact(Edit N).
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split.
2:{ destruct Wu as(live&W);exists live.
pose proof L as((_&_&_&_&_&_&_&_&_&Ts&_) &_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
exact(Yhl1 en z bs pl rows n bo arr tx log buf regions key live L Own AlignKey ltac:(lia)ltac:(rewrite Ts,Tz;reflexivity)Dom Byte High W). }
exact(conj Lz(conj Cz(YelT bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split.
2:{ destruct Wu as(live&W);exists live;pose proof L as((hp&os&fs&Hp&_) &_).
refine(Yem7 en z bs pl rows n bo arr tx log buf regions hp key live L Hp Own AlignKey ltac:(rewrite(f_equal snd Data:globals z=globals en);reflexivity)Dom Byte _ W).
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
split;[exact Lz|split;[exact Cz|]];unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _(proj1(proj2(proj2 balance_cut)))s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init(ex_intro _ false StartW)))).
intros p Sp;apply Ydrv;exact(YcrB cut s pair p Sp).
Qed.
End QcFq.
Module QcFr.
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
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC QET Qh5 Q65 QWQ Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import Qb34 QKG Qby QbYG Qb3O QLV QrH QXD QbXq QcFD QRR QcFp Qb3E Qb3B QcFq QaA Qdi.
Local Abbreviation Yahu:= (YBA(strlit "set_account_balance")[Var Local(strlit "sender");Var Local(strlit "bal")]).
Lemma YhlF {F}(s e:state 64 F):caller_path Yfk YeH e YhlD s ->exists z,evaluate(Yahu,s)=(None,z) /\Yj z=Yj e/\clock z=clock e.
Proof.
intros Path;destruct(YBE _ _ _ _ _ Path)as(z&Run&Fr).
destruct(YAg _ _ _ _ _ Path)as(z' &Run' &E);rewrite Run in Run';injection Run' as<-.
change(evaluate(Seq Yahu(Seq Skip Skip),s)=(None,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yahu,s))as[[r|]last]eqn:Call;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exists last;auto.
Qed.
Theorem YhlG input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->aligned 3 key ->w2n tx<=w2n key ->inv s ->YFn s tx key ->Y8N e tx key.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW.
destruct(YxQ YhlC Yfk _ _ _ _ _ Path(proj1 balance_cut))as(u&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
destruct(YhlE input ctxt s0 k out price s u lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Head ltac:(lia)Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above AlignKey KeyLo Init StartW)as((L&Scan&Empty) &live&Phase).
destruct(YhlF u e Tail)as(z&Call&Frame&Cl).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&val&fin&Args&Look&Body&_&Exit).
assert(Entry:QJ.entry_call u(strlit "set_account_balance") [Var Local(strlit "sender");Var Local(strlit "bal")]pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Call]]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Visit))as Mu.
assert(Su:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Head(proj1(proj2 balance_cut)));exact Sender).
destruct(sender_edit_entry true u _ pc ls rt key(proj1 Mu)eq_refl Su Entry)as(-> &Name).
set(en:=set_locals ls(dec_clock u))in*.
assert(Esite:reached Ygv price(Ysh true)en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|eapply called_run;exact Entry]. }
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Visit);lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
assert(Cf:lower<=clock fin).
{ rewrite Exit in Cl;change(clock fin=clock e)in Cl;lia. }
pose proof(YhlB input ctxt s0 k out price en fin lower true val bs pl rows n bo arr tx log buf cell dir floor key storage live regions D U P Out Price Esite Bo(proj1(Names _ _ Esite))ltac:(intros entry nib AtNib Nib NB b len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Ce Above Empty(or_intror(conj eq_refl eq_refl))AlignKey KeyLo Phase Body Cf)as Present.
change(Y8N(Yj e)tx key);rewrite<-Frame,Exit;exact Present.
Qed.
End QcFr.
Module QcFs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QJ QY QaT Qat Qas Qcx QZ Qab Qac Qc7 QaQ.
Import panLang.
Import QT QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC QET Qh5 QqO QoV Q65.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG QgG Qbd QaW QXX QcF4 QXD QS2 QET QcFR.
Import QcFG QdZ Qgn Qr5 QG QJ QT QQ Qac QY Qah Qai Qak QbY Qc4 Qcb QoV QZ Qab Qnx Qh5 Qcx Qas Qe2 QaM.
Import Parameters.
Import Qcb Qe2 Qc4 Qcx Qas Qak QG QT QJ QQ Qac QY Qai Qnx QET QcFa.
Open Scope N_scope.
  Theorem YhlH input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcQ bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage e/\ (Yis start pl ->Ybe start pl ->YVc pre e pl bo).
Proof.
intros D start U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_&Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta;do 12(split;[assumption|]);exact Words.
Qed.
Theorem YhlI input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcQ bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
destruct(YhlH input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Buf&Fit&Fl&Order&Q&Size&L&Scan&Empty&_).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
exact(conj J(conj B(conj Al(conj Buf(conj Fit(conj Fl(conj Order(conj Q(conj Size(conj L(conj Scan Empty))))))))))).
Qed.
Theorem YhlJ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) -> (forall off,List.In off[48;56] ->Yl e pl off=Yl pre pl off) -> (forall off,List.In off[56;64] ->Yl e bo off=Yl pre bo off) ->YlW bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap PlCells BoCells.
pose proof(YhlI input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap)as Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(FromPre:reached Yae pre(Ydv false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Path))as AtE.
assert(First:first_before(YfK "price")Yfk(Ydv false)=Some Ygv)by(vm_compute;reflexivity).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ FromPre(cut_path_reaches _ _ _ _ _ Head)))as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(Yo3 input ctxt s0 k out YeH e D Ro(reached_trans _ _ _ _ _ _ Site(cut_path_reaches _ _ _ _ _ Tail)))as Sk.
destruct Initial as(Output&Prior).
assert(Each:forall c,cells c ->YLu e bo arr(n2w 0) /\YbR e bo arr pl rows n bs c).
{ intros c InC;destruct(Tables c InC)as(tx&log&buf&dir&floor&key&storage&J&B&Al&Lo&Hi&Fl&_&_&_&L&Scan&_).
exact(Yhke pre e YeH bs pl rows n bo arr tx log buf c dir floor(path_mapped _ _ _ _ M Root)AtE Sk Output(Prior c InC)J B Al Lo Hi Fl(proj1 L)Scan PlCells BoCells). }
destruct Cells as(c&C);split;[exact(proj1(Each c C))|intros d Hd;exact(proj2(Each d Hd))].
Qed.
Theorem YhlK input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Yis start pl ->Ybe start pl ->YlW bo arr pl rows n bs cells e.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Digit Nib.
pose proof Cells as(c&InC).
destruct(YhlH input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC)as(tx&log&buf&dir&floor&key&storage&_&_&_&_&_&_&_&_&_&_&_&_&Words).
destruct(Words Digit Nib)as(Pl&Bo).
exact(YhlJ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap Pl Bo).
Qed.
End QcFs.
Module QcFt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qas Qcx QZ Qab QU Qc7 QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC QET Qh5 QqO Q65.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG Qb3O QgG Qbd QaW QXX QcF4 Q9O Qag QeA Qa6 QS2 QET Qr5 QbYG Qb38 QcFg QcFh Qb3B QcFr Qb3E QcFD QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaI Qak QbY Qc4 Qcb QZ Qab Qnx Qh5 Qcx Qas Qe2 QaM.
Import Parameters.
Import Qcb Qe2 Qc4 Qcx Qas Qak QG QN QT QJ Qaf QQ QY Qai Qnx QET QcFa QcFZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem YhlL input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists out p q tx log buf dir floor key,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in reached QG.entry_call start Yaq out/\reached Yaq out Ygv p/\ reached Ygv p YqS q/\caller_path Yfk YeH e YqS q/\ aligned 3 key/\w2n tx+72<=w2n key/\Ya q(strlit "sender")key/\ YcQ bs pl rows n bo arr tx log buf regions q/\withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor/\ YFn q tx key/\Y8N e tx key/\ YcQ bs pl rows n bo arr tx log buf regions e/\w2n YG<=w2n bs/\w2n bs+80<=w2n key.
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3l start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YV6 start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(YfK "price")Yfk(Ydv false)=Some Ygv)by(vm_compute;reflexivity).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yelk input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkz input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(Yhl0 input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Mb)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
exists out,p,q,tx,log,buf,dir,floor,key;cbv zeta.
pose proof(reached_child _ _ _ _ _ _(reached_root Ygv p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")YdE Yae=true)FromPre));exact Journal. }
destruct(Y0v start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
do 5(split;[assumption|]);split;[lia|];do 4(split;[assumption|]).
split;[exact(YhlG input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order KeyAlign ltac:(lia) (conj Lq(conj Cq Eq))Mq)|].
split;[|split;lia].
exact(proj1(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order(conj Lq(conj Cq Eq)))).
Qed.
End QcFt.
Module QcFu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QSD Q64 QvB QiI Qcx Qas Qe2 Qcb Qan Qae QJ Qb5 QT QQ Qmv QJS.
Open Scope N_scope.
  Theorem YhlM {F}(e site:state 64 F)bo arr pl rows n bs ws tx log buf dir floor fence(msg first:word 64):mapped e ->Yemt e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yn e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YPl site msg fence first ->Ya6 site bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).
Proof.
intros Me((eh&top&He&Ht&Span) &ToSite&Dom&Byte&Globals)Words Group Scan Fence Sponge Bs Floor WT.
pose proof(eq_trans(eq_sym He)Fence)as E;injection E as<-.
destruct WT as(h&warm&Ptr&Al&_).
pose proof(eq_trans(eq_sym Ptr)Ht)as E;injection E as<-.
assert(Keep:forall x,w2n bs<=w2n x ->w2n x+8<=w2n eh ->memory site x=memory e x)by(intros x Lo Hi;apply(Words eh x He);lia).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals site)k=FLOOKUP(globals e)k).
{ intros k[<-|[<-|[<-|[<-|[]]]]];apply Globals;cbn[List.In Yha];tauto. }
split.
- exact(Yd3c e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)eh h Group He Ht Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep).
- apply(Yehl e site bs pl rows n bo arr tx log buf ws dir floor eh h(w2n eh)Me Group(YeDo e eh bs pl rows n bo arr tx log buf ws dir floor(w2n eh)Scan He(N.le_refl _))Bs ltac:(lia)He Ht Al Span Dom Byte Keep Names).
Qed.
End QcFu.
Module QcFv.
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
Import QG QJ QQ QaX QU QN QT Qad Qac QY QaI Qnx Qan QKG Qb2f Qb2o Qb2n Qmv Qb2d Qae Qb2x Q7C Qb1M QkC Qh5 Qbk Qa5 Qb1c QFu QS2 QaM Qb2e Qai Qb2y Qlf QCB Qb2z Qb3P Qy0 Qag QJS Qb3d Qb3c QSD QbLL Qg7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells(watch:state 64 F->word 64->Prop):let inv:=YlW bo arr pl rows n bs cells(F:=F)in(forall e h,caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->inv e ->Yn e h ->forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)mid ->lower<=clock site ->caller_path Yol YcT site(Ydv false)mid -> (exists c,cells c) ->w2n YG<=w2n pl ->w2n bs<=w2n bo -> (forall e,caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->inv e/\YekQ e bs(w2n YG)) -> (forall e a mv,caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->(forall h,Yn e h ->w2n h<=w2n mv) ->warming_key_count a/\warming_row_inputs a) -> (forall e a u mv,caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->Yn a mv ->(forall h,Yn e h ->w2n h<=w2n mv) ->reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\Yeki u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->Yeki u key(fun y=>y=x)) -> (forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\inv site/\ ((forall e,caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\ exists e,caller_path Yfk YeH e(Ydv false)mid/\lower<=clock e/\ Yemt e site/\Yems e site/\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(YxQ YmK Yol _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YxQ Yfk YmK _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yas _ _ _ _ Ras)as Ta;pose proof(Yas _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie&Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(YekW start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeYd start mid lower M B U P Mid ltac:(pose proof(Yas _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm e a mv ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit Order)as((k&Nk&Bound) &Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(Yek9 mid a h mv(n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Yby5 start e YeH M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n mv)by(intros x W;pose proof(WordRange e eh ToE ltac:(lia)Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(YbO site mv 152/\YbO site mv 160) /\Ya site(strlit "m")mv/\YPl site mv mv first/\ (forall valid,(forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab ->Yejz s1 mv valid) ->Yek0 site mv valid) /\Yek1 a site mv/\Yek2 a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site(watch e)WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists YcZ,YcY;exact Lay)KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA&TX);split;[|exact(conj KA TX)].
destruct(YelA start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L&R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia)EtoA ToA Ha Order R Sender Keep)as(key&Name&Pair&Words).
split;[exact(Yeko a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name Pair)|].
intros x W;exact(Yekp u key(clock site)x(path_mapped _ _ _ _ Ma R)Name(Words x W)).
- exact After. }
destruct Fr as((first&Links&Named&Tables&Target&Header&Older) &Fr&Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(YekP start e a eh bo arr pl rows n bs cells YcZ YcY M AtE EtoA He Le Cells Ie);[|exact(YekV start e M B AtE)].
intros d x D Read;exact(YekS e eh bs pl rows n bo arr d _ He(proj2 Ie d D)Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold Ya in Named,Hm0;rewrite Named in Hm0;injection Hm0 as<-;exact Links|].
split;[exact(YeeU bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras)Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(YF8 bo arr pl rows n bs cells e eh a Ma(reached_byte_order _ _ _ _ Rea)Fa)as(_&_&_&_&K1).
destruct(YF8 bo arr pl rows n bs cells a mv site Ms(reached_byte_order _ _ _ _ Ras)Fr)as(_&_& (top&Ht&Low&High) &_&K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key[->|In].
+exact(proj2(Yaf _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me) (proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top&warm&Ptr&Al&Lim&Room&Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older(Yemh start a site mv(proj1 M)Ma Ha Limit AtA Header)))))))))].
apply(Target(Yemp e));intros sn s1 tab Q Edge Tab.
exact(proj2(Yemq start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia)Ie He x W)as(Floor&BoundX);exact(YelG e a eh _ _ x Me He Le(YekV start e M B AtE)EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c&C).
apply(YelB a site mv bs pl rows n bo arr c cells Ma(path_mapped _ _ _ _ Ma Ras) (reached_byte_order _ _ _ _ Ras)Ha C(proj2 Ia c C));[|exact Fr].
apply(YelB e a eh bs pl rows n bo arr c cells Me Ma(reached_byte_order _ _ _ _ Rea)He C(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End QcFv.
Module QcFw.
Import QxM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QTr QdO Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qat Qas Qaa QZ Qab QU Qad Qac Qc7 QaQ.
Import panLang.
Import Qaw QT QaI.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QXX Qag QeA Qa6 Qb34 QcFS QvP QET Qyp Qyo Qb8 Qlf QSD Qmv Qb2n Qb2o Qb3P Qb3E QcFT Qb3d QIT Qev QcFU QqB QcFV QcFW Qof QcFY QPu QaR QdO Qan QaT Qat Qaa Qc7 QaQ.
Import Qr5 QWQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaI Qak QbY Qc4 Qcb QZ Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import Qb3E QcFa QSD Qas Qcb Qan Qae QG QJ Qa5 QY QaI Qai QU QN QT QQ Qah Qaf Qac Qev QTr QKG Qmv Qb3d Qad QxM Qof QZ QPu QIT QcFs QcFt QcFu QcFv Qg7.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall pre m site,reached QG.entry_call start Yae pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\Yql pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yol YcT site(Ydv false)m ->lower<=clock site ->inv m ->YeYl bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\ inv site/\ ((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\exists e,caller_path Yfk YeH e(Ydv false)m/\ lower<=clock e/\Yemt e site/\Yl site bo 24=Yl e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YvE e bs prop ->YvE site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (Yhkk e bs pl rows n bo arr protected/\YW4 e/\Yg44 e bs) ->Yhkm e lower ->forall c,cells c ->YQi start site bo arr pl rows n bs c protected).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YxD input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Ymg input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeiz start pre m lower bs pl rows n bo arr c M(Yaa _ _ _ D)U P ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->caller_path YmK YkG a YeH e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yeki u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhlL input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YemE start e a u bs pl rows n bo arr tx log buf key mv _ M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yelz u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\inv site/\((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\ exists e,caller_path Yfk YeH e(Ydv false)m/\lower<=clock e/\ inv e/\Yemt e site/\Yems e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhkg e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yae pre YcT site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YN _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")YdE Yae=true)LocalSite));exact J.
+split.
*rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ PreCode(eq_refl:keeps_key Ybm Yht Yae=true)LocalSite));exact B.
*split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg&YhlN&Named&WarmTables&Value&Origin).
pose proof(YhlM e site bo arr pl rows n bs d tx log buf dir floor fence msg YhlN(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor WarmTables)as(SiteGroup&Bounded).
pose proof(Yfo5 e site bs pl rows n bo arr tx log buf d dir floor fence(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor)as Registration.
assert(SenderRegion:YOX site bs tx msg fence YhlN).
{ pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhkq e site bs pl rows n bo arr tx log buf msg fence YhlN _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yha];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
exists key;eexists;exact(conj SenderCell(conj Query(Yzj site bs tx msg fence YhlN _ Owned))). }
pose proof Origin as(a0&_&_&_&_&_&_&_&_&gas&bank&available&RegWord&BankWord&Free&Sum&Cap).
pose proof(Yg45 e site msg bs Value InBlock)as Range.
assert(EmptyEnv:Yl site msg 24=Word(n2w 0) ->YhR site msg fence).
{ intro Zero;apply(Yhkn e site msg YhlN fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(Yekp u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ YhlN(conj Named(conj WarmTables(conj(ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0&os&fs&Hp0&_&_&BT&TxEnd&_).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as<-.
pose proof Data as(_&_&Dom&Byte&Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(YenJ e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=Yhkj e site bs pl rows n bo arr tx log buf h0 protected Group(GapE tx log buf Group)Hp0 LoProtected HiProtected ltac:(lia)Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In Yha];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhlK input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbO site msg 152/\YbO site msg 160) /\inv site/\ ((forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yql e bs bo arr) ->Yql site bs bo arr) /\ exists e,caller_path Yfk YeH e(Ydv false)m/\ lower<=clock e/\ Yemt e site/\Yems e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yaa _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhkf e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(Yemr start e a sn s1 mv tab M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End QcFw.
Module QcFx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QN QJ QY QaT Qat Qas Qab QaQ.
Import panLang.
Import QT.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5.
Import extra.
Import SiteTracker QbX.
Import Qa5 Qag QeA Qa6 Qc4 Qnx Qr5 QvP QET Qmv QaE Qh5.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Lemma YhlO {F}(en site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->YlW bo arr pl rows n bs cells en ->cells c ->reached Yae en YcT site ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr.
Proof.
intros C(_&All)Cc R Js.
destruct(All c Cc)as(_& (idx&hp&key&j&owner&tab&_&_&Log&_&_&_&End&Gap&_) &_).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C(eq_refl:keeps_key(strlit "journal")YdE Yae=true)R))in Js.
rewrite Log in Js;injection Js as<-.
exact(conj End Gap).
Qed.
  Lemma YhlP {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->YlW bo arr pl rows n bs cells en ->cells c ->evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->caller_path Yol YcT site(Ydv false)mid ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached Yae en YcT site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(YhlO en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E&G);lia.
Qed.
End QcFx.
Module QcFy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qai QG QN QJ QY QaT Qat Qau Qaz Qas Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem YhlQ input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,regions b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->query_owned regions key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YcQ bs pl rows n bo arr tx log buf regions t/\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YD b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(Yelm input ctxt s0 k s t lower key rv D U P(reached_trans _ _ _ _ _ _ Out Site)Run Cut Sender)as(next&last&Visit&Rest&Exit&Name&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia)High Q L C)as(Ln&Cn&First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Site Visit)Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt&Ct&Words).
split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End QcFy.
Module QcFz.
Import QbJz.
Import alignment.
Import QyH QaX.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qda QJ.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI Qf0 QtU QbX QlY QyH QbJz Qab QaNZ.
Local Opaque evaluate Yi guestAst Yh.
Local Definition YhlR:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition YhlS:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem YhlT {F}(s b:state 64 F)tx tag:code s=Yi ->caller_path(YfK "lst")YbDa b YPo s ->Ya b(strlit "tx")tx ->Ya b(strlit "t")tag ->Yl b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(Y9w _ _ _ _ _ Path)as P.
change(follows_route[seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second]YPo s YbDa b)in P.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct P as(q&u& [= <-] &_&P)).
change(follows_route[seq_second;seq_second](Seq YhlR(Seq YhlS YbDa))u5 YbDa b)in P.
destruct P as(q&after_store& [= <-] &StoreEdge&q' &v& [= <-] &GuardEdge&_& ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(YhlR,?before)=(None,?post),B:evaluate(YhlS,?post)=(None,b) |- _=>rename A into Put;rename B into Check end.
pose proof(YcRf _ _ _ _ _ Check)as B.
subst b.
destruct(Ybr _ _ _ _ Put)as(Loc&G).
unfold Ya in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(YbT _ after_store _(loc "t")_ tag(Ybj _ _ tx(n2w 0)Tx)Tag Put)as(_&Cell&_).
exact Cell.
Qed.
End QcFz.
Module QcG0.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qo0 Qa7X Qbl QlY Qg2 QcA QgM.
Import alignment.
Import QaXg QbJu QaX QbJx QbK0 QcA.
Local Abbreviation choice:=(Seq YfkK(Seq YfkJ YfkL)).
Local Opaque evaluate Yi guestAst.
Local Example choice_scoped:prefix_target Y6m[strlit "t";strlit "tx"]after_slices=Some choice.
Proof. reflexivity. Qed.
Local Lemma YhlU {F}:@Yfka 8 F(before_mark Y6m after_slices).
Proof.
cbv[after_slices YbDa YPo YbDY YbDZ prefix_target YfK Y6m YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply ProofBatch0087.QbJx.prefix_read;reflexivity|apply ProofBatch0087.QbJx.prefix_store;split;vm_compute;discriminate||reflexivity|apply ProofBatch0087.QbJx.prefix_seq;[reflexivity| |]|apply ProofBatch0087.QbJx.prefix_if|apply ProofBatch0087.QbJx.prefix_decl;[discriminate|]|apply ProofBatch0087.QbJx.prefix_framed_call;[lia|first[exact(@YcqI F)|exact(@YcqH F)|exact(@YbBz F)|exact(@YcqJ F)]]|apply ProofBatch0087.QbJx.prefix_bind;[lia|discriminate|exact(@YcqK F)|]].
Qed.
Theorem YhlV {F}(en b:state 64 F)tx hp fp sp:mapped en ->Ya en(strlit "tx")tx ->aligned 3 tx ->YaH en hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->caller_path Y6m choice b after_slices en ->Yl b tx 0=Yl en tx 0/\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(YfS _ _ _ _ _ Route)as(z&E&Data).
destruct(YhlU en z tx hp fp sp M P O T A Fit E)as(_&Words).
unfold Yl;rewrite<-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- exact(Yfl2 _ _ _ _ _ _ Route choice_scoped _(or_introl eq_refl)).
Qed.
End QcG0.
Module QcG1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa7 Qbg QaM.
Import panProps.
Import Ast.
Import Qa0Z QVa QyP QQ QbJj Q1N Qda QbJu.
Local Opaque evaluate Yi guestAst YfkL.
Lemma YhlW {F}(s t:state 64 F)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Ya s(strlit "t")(n2w 4) ->Yrp s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(YfkK,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower(loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold YfkK in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(YfkI true,s)=(None,t))in Run.
destruct(YbFD _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
split;[apply Yat;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),YadN in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfk6 en z arr count lo hi j tab val M ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Rows J End Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
Qed.
End QcG1.
Module QcG2.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QaK QaN QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qaa Qa7 QaO QaM.
Import panProps.
Import Ast.
Import Qa0Z QyP QQ Q1N Qda QaB QbJu QbJx QaXg Qo0 Qel QaQ.
Import alignment.
Local Opaque evaluate Yi guestAst YfkL.
Import QcG1 QdV.
Local Example returns_tx:YbQo(strlit "tx")YfkL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhlX {F}(s t:state 64 F):evaluate(YfkK,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold YfkK;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower(loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem YhlY {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq YfkK(Seq YfkJ YfkL),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->Yrp b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaH b hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp -> (exists tag,Ya b(strlit "t")tag) /\Yl fin tx 0=Yl b tx 0/\ (Ya b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx/\Yl fin tx 152=panSem.Word key/\lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaG YfkK _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaG YfkJ _ c fin ret eq_refl Rest)as(after&Put&Tail).
assert(Choice:@Yfka 8 F YfkK).
{ unfold YfkK;apply ProofBatch0087.QbJx.prefix_if;unfold YfkI,YQj;apply ProofBatch0087.QbJx.prefix_framed_call;try lia;[apply YbBz|apply YcqJ]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&Prev).
assert(T:Ya c(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YfkK eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));exact T).
assert(Pa:YaH after hp fp sp)by(unfold YaH;rewrite(proj2(Ybr _ _ _ _ Put));exact Pc).
pose proof(Yfkc after fin tx hp fp sp ret(YI _ _ _ _ Put(YI _ _ _ _ Read Mb))Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
split;[exact(YhlX _ _ Read)|split].
- unfold Yl;rewrite Keep by lia.
rewrite(YtE c after _ _(tx+n2w 152)%w(w2n tx+8)(YI _ _ _ _ Read Mb)(Ybj c _ tx(n2w 152)T)ltac:(lia)Put)by lia.
apply Prev;lia.
- intros Tag;destruct(YhlW b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_&key&W&Bounds).
destruct(YbT c after _(loc "w")_ key(Ybj c _ tx(n2w 152)T)W Put)as(_&Cell&_).
exists key;split;[eapply(YbQp _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yl;rewrite Keep by lia;exact Cell.
Qed.
End QcG2.
Module QcG3.
Import Qae QbK0 QaWX QbJw QbJz Qbg Qdy.
Import alignment.
Import QyH QbN QaX.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ QfX Qbq Qbb QZ.
Import Parameters SourceSemantics.
Import Qad Qax Qij Qa4 ProtectedGlobal Qbq.
Import Q5X Q7j QWx Qa7 QgI Qiw Qf0 Qar Q5z QtU QbX Qa7X QA7 Qbl QlY QbJu QbJy QyP.
Local Example read_path:prefix_target Y6m[strlit "tx";strlit "lst"]after_slices=Some(Seq YfkK(Seq YfkJ YfkL)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y6m after_slices)=true/\ call_global_check heap_key(enabled YbDX)(before_mark Y6m after_slices)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match after_slices with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq YfkK(Seq YfkJ YfkL).
Local Example arr_path:unique_route(spine_route Y6m after_arr)Y6m after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->caller_path Y6m at_recipient t after_slices s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y9w _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y6m after_arr)after_slices s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaS. }
unfold Ya;rewrite(YnB _ _ _ _(strlit "arr")u t arr_path eq_refl(YfE _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->Ya s(strlit "nfields")fields ->caller_path Y6m at_recipient t after_slices s ->count=fields.
Proof.
intros L N P;pose proof(Y9w _ _ _ _ _ P)as Path.
destruct Path as(q&u& [= <-] &Edge&q' &v& [= <-] &Check&Tail).
assert(Names:forall name,name<>strlit "arr" ->FLOOKUP(locals u)name=FLOOKUP(locals s)name).
{ inversion Edge;subst;intros name Ne;cbn[set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
inversion Check;subst;match goal with H:evaluate(If _ _ _,_)=(None,_)|-_=>rename H into Test end.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
rewrite(Names(strlit "lst")ltac:(discriminate)),(Names(strlit "nfields")ltac:(discriminate)),L,N in Test.
destruct(classical_dec(count=fields))as[Eq|Ne];[exact Eq|].
change((if negb(bool_decide((if negb(bool_decide(count=fields))then n2w 1 else n2w 0)= (n2w 0:word 64)))then evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)else evaluate(Skip,u))=(None,v))in Test.
destruct(bool_decide(count=fields))eqn:C in Test;[apply bool_decide_spec in C;contradiction|].
change(evaluate(Raise(strlit "TxErr")(Const(n2w 4)),u)=(None,v))in Test;rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test;repeat match type of Test with context[match ?x with _=>_ end]=>destruct x in Test end;discriminate.
Qed.
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->lookup_code Yi name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:mapped en ->YaH en h f sp ->YbD h f sp ->w2n p+w2n rem<=w2n h ->args=[ValWord p;ValWord rem] ->lookup_code Yi YbBY args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->exists count,out=panSem.RStruct[ValWord h;ValWord count] /\Yrp mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycmi(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(YfK "tx")[strlit "p";strlit "len"]YxM=Some YbDZ.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbDX)(before_mark(YfK "tx")YxM)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcFz QcG0 QcG2.
Theorem YhlZ {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(YxM,s)=(Some(panSem.Return ret),t) ->exists b pre tx arr count j,reached YxM s YbDa b/\reached YxM s YfkK pre/\Ya pre(strlit "tx")tx/\ FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\ Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\Yfkx b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->Yrp pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),Yrp pre arr(w2n count)lo hi ->hi+7<=w2n tab ->exists key,ret=ValWord tx/\Yl t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\ (Yl t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(Yhh _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YsJ _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbH _ _ _ _ R1);apply M]).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhh _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbH _ _ _ _ Rb);apply M]).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDb _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBo(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yhh _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbDb _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yac h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(YsJ _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(YsJ _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct Yfkv as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct Yfku as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(Yfl2 _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbDb _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(Yfl6 F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(YfkZ second pre tx h(w2n n) (Yac h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yfke pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yl;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(YhlY pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(YhlV second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(YhlT first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yl in Is4;rewrite EndMem in Is4.
change(Yl last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yq by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yl b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;auto.
Qed.
Theorem Yhla {F}(s t:state 64 F)ret src bytes base:mapped s ->YZ s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->Yn s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->evaluate(YxM,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\ (Yl t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(YhlZ s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End QcG3.
Module QcG4.
Import Qae QbJz.
Import alignment.
Import QaX.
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
Import QN QT.
Open Scope N_scope.
Import Qiv Qa1 QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QaA QtU QbX Qa7X QlY QcG3.
Local Lemma Yhlb {F}(en:state 64 F)name body pc params sh(p len:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->lookup_code Yi name[ValWord p;ValWord len]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma Yhlc {F}(s t:state 64 F)len rv:Ya s(strlit "len")len ->evaluate(YxM,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite<-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in YxM with Seq ?p ?q=>destruct(YdO p q s t rv(Qiv.YPp(fun _=>false)(fun _=>False)ltac:(intros;discriminate)p eq_refl)Run)as(u&Guard&_)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem Yhld {F}(s t:state 64 F)rv p len base:mapped s ->YZ s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\ (Yl t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YxM,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YxM,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(Yhlb(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:YZ(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(Yhla(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhlc _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Theorem Yhle {F}(s t:state 64 F)rv p len base:mapped s ->YZ s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yl t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(Yhld s t rv p len base M Aren P Len H Fit Run)as(key&V&W&B&_);exists key;auto.
Qed.
End QcG4.
Module QcG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaVK QaTx Qhu QhC Qda.
Import asm.
Import lemmas.
Definition Yhlf:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition Yhlg:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma Yhlh {F}(s:state 64 F)arr n j pl vs:Ya s(strlit "ptxs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->YciR s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&_&Range).
assert(Pa:eval s Yhlf=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yvy s _ _ arr(n2w j)16 Arr I);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s Yhlg=Some(ValWord(Ynm arr j))).
{ cbn[Yhlg scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Ynm arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Ynm;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhlf;panLang.Load One Yhlg]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhlf))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One Yhlg))as[b|]eqn:B;[|discriminate].
pose proof(Ycgf s _ _ _ _ Pa P A)as ->;pose proof(Ycgf s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
End QcG5.
Module QcG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX QbN QEX.
Theorem Yhli {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u ->exists iter ls rv last,reached QG.entry_call start YdC iter/\reached YdC iter YHy u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ FLOOKUP(locals u)(strlit "tx")=Some rv/\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\ FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeX _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ymq[seq_second;seq_first]YcpG _ _ _ _ _ YHy iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcG6.
Module QcG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX.
Import extra.
Import Qan QB1 QcG4 QcG5 QQG QcG6.
Theorem Yhlj {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u -> (forall iter,reached QG.entry_call start YdC iter ->reached YdC iter YHy u ->YyQ iter) ->exists iter p len base key,reached YdC iter YHy u/\reached QG.entry_call start YdC iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ (Yl u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbD next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcG6.Yhli start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhlh iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(QcG4.Yhlb(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:YZ(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(Yhld(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(YcqR(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yl in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Yl;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaH;rewrite G;exact Last|auto].
Qed.
Theorem Yhlk {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u -> (forall iter,reached QG.entry_call start YdC iter ->reached YdC iter YHy u ->YyQ iter) ->exists iter p len base key,reached YdC iter YHy u/\reached QG.entry_call start YdC iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbD next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhlj start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&_&Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.
Theorem Yhll {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u -> (forall iter,reached QG.entry_call start YdC iter ->reached YdC iter YHy u ->YyQ iter) ->exists iter p len base key,reached YdC iter YHy u/\reached QG.entry_call start YdC iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yl u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base) /\ w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbD next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhlk start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low&High&_)];auto|exact Rest].
Qed.
End QcG7.
Module QcG8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QU QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import Qan.
Definition Yhlm {F}(s:state 64 F)tx key:=Ya s(strlit "tx")tx/\Yl s tx 152=panSem.Word key/\ (key=n2w 0 \/w2n key+27<=w2n tx) /\w2n YG<=w2n tx/\ exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\w2n tx+400<=w2n hp.
End QcG8.
Module QcG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import Qda.
Lemma Yhln {F}(s en:state 64 F)tx:code s=Yi ->Ya s(strlit "tx")tx ->child_run YHy s Yae en ->Ya en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold YHy in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_)end.
cbn[extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yae,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
reflexivity.
Qed.
End QcG9.
Module QcGA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaTx QhC.
Import asm.
Import lemmas.
Import QaI QcG7 QcG5 QQG QP4 QcG8 QcG9 Qan.
Lemma Yhlo {F}(s:state 64 F)p len:YyQ s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->w2n YG<=w2n p.
Proof.
intros(arr&n&j&pl&base&Arr&I&J&Rows&_)Args.
destruct(Rows j J)as(ptr&size&P&L&Floor&Range).
assert(Pa:eval s Yhlf=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yvy s _ _ arr(n2w j)16 Arr I);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhlf;panLang.Load One Yhlg]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhlf))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One Yhlg))as[b|];[|discriminate].
rewrite(Ycgf s _ _ _ _ Pa P A)in Args;injection Args as ->_;exact Floor.
Qed.
Theorem Yhlp {F}(start en:state 64 F)lower(floor:N):mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\forall hp,Yn iter hp ->floor<=w2n hp) ->exists tx key,floor<=w2n tx/\Yhlm en tx key/\aligned 3 tx/\(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros M R Cut Bounds;destruct(YcpN start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(OnPath:forall iter,reached QG.entry_call start YdC iter ->reached YdC iter YHy u ->YyQ iter/\forall hp,Yn iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(Yas _ _ _ _ To);lia|exact Site]. }
destruct(Yhll start u M At(fun iter Site To=>proj1(OnPath iter Site To)))as(iter&p&len&tx&key&To&Site&Args&Hp&Tx&Cell&K&Low&hp&fp&sp&Ptr&Ord&Fit).
destruct(OnPath iter Site To)as(Bd&Size).
pose proof(Yhlo iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr&n&j&pl&base&_&_&_&_& (h&f&sp0&P&O) &_).
unfold Yn in Hp;rewrite(proj1 P)in Hp;injection Hp as<-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(Yhln u en tx(proj1(path_mapped _ _ _ _ M At))Tx Edge)|].
split;[unfold Yl in*;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold YaH;rewrite G;exact Ptr|auto].
Qed.
Theorem Yhlq {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->Ya en(strlit "tx")tx ->Yl en tx 152=panSem.Word(n2w 0) ->Yl en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(YcpN start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start YdC iter ->reached YdC iter YHy u ->YyQ iter).
{ intros iter Site To;apply Input;[pose proof(Yas _ _ _ _ To);lia|exact Site]. }
destruct(Yhlj start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhln u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
unfold Yl in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as<-.
specialize(Typed Is4);pose proof(Yhlo iter p len(Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n YG)with 2701132496 in Floor;lia.
Qed.
End QcGA.
Module QcGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QPM QaP QbW Qab Qai QLC QvP Qh5 QqB QM0 Qcb.
Import alignment.
Import QoN QcGA QcG8 QQG Qan.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(YgP first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Lemma Yhlr iter:reached QG.entry_call start YdC iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
apply(YewL first bo arr pl rows n bs ws head(dec_clock head)eq_refl).
refine(Yefi start lower guard(YewL first bo arr pl rows n bs ws)_ Body init head j M R Hist _(Seed init R)).
- intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(Yej4 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeYk start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
+intros c C;exact(YeAj start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.
Theorem Yhls en:reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->exists tx key,w2n arr+128<=w2n tx/\Yhlm en tx key/\aligned 3 tx/\ (key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros At Cut Input;apply(Yhlp start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(Yhlr iter Site Time)as(_& [Out _] &_).
destruct Out as(h&buf&block&tab&_&_&_&_& (_&_& (top&Ptr&Bound) &_) &_).
intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Guarded.
End QcGB.
Module QcGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QPM QaP Qab Qai QvP Qh5.
Import alignment.
Import QoN QcGB.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(YgP first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
End Guarded.
End QcGC.
Module QcGD.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaZ Q3N Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI Qf0 Qar QaA QtU QbX QlY Qg2 QcA QUi Qa5l QgM.
Import alignment.
Import QaX Qk2 QbJw Qb3w QdS Qa5k.
Definition Yhlt:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition Yhlu off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:YPo=Seq Yhlt(Seq(Yhlu 384(strlit "p"))(Seq(Yhlu 392(strlit "len"))YfkX)).
Proof. reflexivity. Qed.
Theorem Yhlv {F}(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(Yhlt,s)=(None,t) ->globals t=globals s/\locals t=locals s/\Yauz t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&mid&Args&Look&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y9D s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity)eq_refl(proj1 M)Look Al ltac:(pose proof(w2n_lt hp);lia)Run)as(G&_).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),Y0m in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
refine(YavA 400(set_locals(FEMPTY|++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s))mid tx v ltac:(vm_compute;reflexivity)eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia)Run).
Unshelve. all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yhlw {F}(s b:state 64 F)tx hp fp sp ptr len:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "len")len ->caller_path(YfK "lst")YbDa b YPo s ->forall off,off=208 \/off=216 ->Yl b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u&Clear&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v&PutP&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w&PutN&Tail).
destruct(Yhlv s u tx hp fp sp M A O T Al Fit Clear)as(Gu&Lu&Zero).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite Lu;exact T).
assert(Pu:Ya u(strlit "p")ptr)by(unfold Ya;rewrite Lu;exact Ptr).
destruct(YbT u v _(Var Local(strlit "p"))_ ptr(Ybj _ _ _(n2w 384)Tu)Pu PutP)as(_&_&Kp).
destruct(Ybr _ _ _ _ PutP)as(Lv&Gv).
assert(Tv:Ya v tx_key tx)by(unfold Ya;rewrite Lv;exact Tu).
assert(Nv:Ya v(strlit "len")len)by(unfold Ya;rewrite Lv,Lu;exact Len).
destruct(YbT v w _(Var Local(strlit "len"))_ len(Ybj _ _ _(n2w 392)Tv)Nv PutN)as(_&_&Kn).
destruct(Ybr _ _ _ _ PutN)as(Lw&Gw).
assert(Tw:Ya w tx_key tx)by(unfold Ya;rewrite Lw;exact Tv).
assert(Aw:YaH w hp fp sp)by(unfold YaH;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(YI _ _ _ _ PutN(YI _ _ _ _ PutP(YI _ _ _ _ Clear M))).
destruct(YfS _ _ _ _ _ Tail)as(z&Run&Same).
destruct(YfkY w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate)Fit Run)as(_&Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply Yq;pose proof(w2n_lt hp);lia).
unfold Yl;rewrite<-(f_equal fst Same:memory z=memory b),(Keep(tx+n2w off)%w ltac:(lia)ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcGD.
Module QcGE.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ QfX Qaj Qbb QZ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO QgI Qiw Qf0 Qar Q5z QtU QbX Qa7X QA7 QlY Qa0a QyP QaWX QaN Qb3w Q0m.
Example nfields_range:pvrange(strlit "nfields")(YfK "lst")YPo 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.
Import QcGD.
Theorem Yhlx {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YxM,s)=(Some(panSem.Return rv),t) ->exists(second last:state 64 F)tx h cnt fp sp,(forall off,off=208 \/off=216 ->Yl second tx off=panSem.Word(n2w 0)) /\reached YxM s after_slices second/\ evaluate(after_slices,second)=(Some(panSem.Return rv),last) /\Yx t=Yx last/\mapped second/\ Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\ FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\ Yrp second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\ YaH second(Yac h(n2w(w2n cnt*16)))fp sp/\YbD(Yac h(n2w(w2n cnt*16)))fp sp/\ w2n h+w2n cnt*16<=w2n(Yac h(n2w(w2n cnt*16))) /\ (forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:YZ s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof E as E0;rewrite Sh in E0.
destruct(YPm _ _ _ _ _ _ _ E0)as(G0&_);intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(Yhh _ _ _ _ tx_alloc_keys _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&Slots1&Bind1).
destruct(YsJ _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbDb _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbH _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(Yhh _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Zero:forall off,off=208 \/off=216 ->Yl b hp0 off=panSem.Word(n2w 0)).
{ refine(Yhlw first b hp0(Yac hp0(n2w 400))fp sp src n M1 P1 O1 T1(proj1(proj2(proj2(proj2(proj2(proj2 O))))))_ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbH _ _ _ _ Rb);apply M]).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDb _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfY7(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
  destruct after_tx_alloc_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&e2&sh3&e3&g1&rest1&g2&er&ea&st3a&st3b&eg&ega&Sh2&Fp&Fl&Fr&_).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&_&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&_&Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y&Disp&Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUE _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaN.Ybg _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaN.Ybg _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybr _ _ _ _ St1)as(K1&_);destruct(Ybr _ _ _ _ St2)as(K2&_).
destruct(Ybr _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YI _ _ _ _ St2(YI _ _ _ _ St1(YI _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(Yenv x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAq st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
  destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbBY with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(Ycmi c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBo c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2& (_&_&Old) &_).
injection Eq as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _ c _ _ Slices Mb).
destruct(YsJ _ _ _ _ _ Path2 _ _ Bind2)as(ex2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as<-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as<- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as<-.
exists second,z3,hp0,(Yac hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite Yq by(pose proof(w2n_lt(Yac hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(Yenw second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End QcGE.
Module QcGF.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ QQ Qdd QhC QZ.
Import Parameters SourceSemantics.
Import QVa Qad Qax ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO QaK Qo0.
Lemma Yhly p i:w2n p+w2n i*24+24<=dimword 64 -> (Yg1 p i 24+n2w 8)%w<>(Yg1 p i 24+n2w 0)%w/\(Yg1 p i 24+n2w 16)%w<>(Yg1 p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(YbCB p i 0 Room ltac:(lia))as A0;pose proof(YbCB p i 8 Room ltac:(lia))as A8;pose proof(YbCB p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.
  Lemma Yhlz {F} (s t:state 64 F)p i addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YZw=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbB6,s)=(None,t) ->memory t(Yg1 p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(Yd3 _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yvy _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Rest)as(u&First&T);destruct(Ya5 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya5 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(Yg1 p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybr _ _ _ _ First))as Lu;pose proof(proj1(Ybr _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(Yg1 p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(Yg1 p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YZw=Some(ValWord count))by(rewrite(YbBC v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbT _ _ _(loc "addr")_ addr(Ybj _ _ _(n2w 0)R)Addr First)as(_&W0&_).
destruct(YbT _ _ _(loc "keys")_ keys(Ybj _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(Yc5 _ _ _ _ End)as(new&_& ->).
destruct(Yhly p i Room)as(D8&D16).
change(memory z(Yg1 p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.
Theorem Yhm0 {F} (s t:state 64 F)p i addr:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbB5,s)=(None,t) ->memory t(Yg1 p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YZw;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args.
destruct(eval s YZw)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 child mid _ _(proj1 M)Size Call)as(base&_&_&_& -> &_&_).
rewrite keys_shape in Body;destruct(Yd3 _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Both)as(z&Loop&Finish).
assert(K:Ya start(strlit "keys")base)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YZw=Some(ValWord count))by(rewrite(YbBC start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,QaN.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaN.Ybg k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(Yg1 p i 24+n2w 0)%w=panSem.Word addr);apply(Yhlz z u p i addr base count);try assumption.
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbBC z start(Kept YbB3 eq_refl));exact Ns.
Qed.
Import Qa0Z QyP QaWX QbJj Qar.
Lemma Yhm1 {F} g eid arg tail(s t:state 64 F):evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Definition Yhm2(off:N):exp 64:=if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition Yhm3:list(exp 64):=[panLang.Load One(Yhm2 0);panLang.Load One(Yhm2 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,YBB=DecCall(strlit "it")sh1(strlit "rlp_item")Yhm3(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")sla(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa YbB5)))))).
Proof. do 10 eexists;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhm4 {F}(s t:state 64 F)hp fp sp p i arr cnt lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Yrp s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YBB,s)=(None,t) ->exists k,memory t(Yg1 p i 24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1&e1&a1&sh2&e2&a2&sh4&sla&sh5&soa&Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhm2 0)=Some(ValWord(YmG arr i))).
{ cbn[Yhm2 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold YmG,Yg1.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhm2 8)=Some(ValWord(YmG arr i+n2w 8)%w)).
{ cbn[Yhm2 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold YmG,Yg1.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold Yhm3 in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhm2 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhm2 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(YgT _ _ _ R)as(a0& ->);destruct(YgT _ _ _ S)as(b0& ->).
pose proof(YlY _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(YlY _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAl src bytes val hi(YaAk src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbC0(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(Yhm1 _ _ _ _ _ _ Body)as(_&Body1).
destruct(Yhn _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(Yhm1 _ _ _ _ _ _ Body2)as(G2&Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0&n0&Dz&L0&_&S0).
destruct(Yhn _ _ _ _ _ _ _ Body3)as(vs3&pc3&ls3&rt3&val3&z3&u3&Args3&Look3&Call3&Body4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,YadN in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:Ya c3(strlit "arr")n1)by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c3(strlit "i")(n2w 0))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:Ya c3(strlit "width")(n2w 20))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(Yfk5 c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key& -> &K0&K20).
pose proof(YI _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(Yhn _ _ _ _ _ _ _ Body4)as(vs4&pc4&ls4&rt4&val4&z4&u4&_&Look4&Call4&Body5& ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=Yi)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate];exact(YI _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(Yhn _ _ _ _ _ _ _ Body5)as(vs5&pc5&ls5&rt5&val5&z5&u5&_&Look5&Call5&Keys& ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=Yi)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_&&_)%bool in Look5;[injection Look5 as<- _ _|discriminate];exact(YI _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:Ya st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:Ya st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:Ya st5(strlit "addr")key)by(unfold st5,st4,st3,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yhm0 st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End QcGF.
Module QcGG.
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
Import QN QT.
Open Scope N_scope.
Import QeM Qiv Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ Qfj Qaa QQ Qaj QhC.
Import Parameters SourceSemantics.
Import QjB QVa Qdo Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Qa0Z QyP QaWX Qar QcGF.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:Yrp s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->Yrp t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YAm arr j 8)as(A0&A8).
assert(W0:w2n(YmG arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(YmG arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Yg1 p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbCB p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaH s hp fp sp ->YbD hp fp sp ->Yrp s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yko 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Yg1 p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(Yg1 p(n2w j)24+n2w 0)%w=memory s(Yg1 p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yko 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhm4(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbC9(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaN.Ybg(strlit "lst")YBB eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhI(strlit "i")YBB 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbCB p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:Yrp u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbC3(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbC3(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXz Q5z Qiw QgI Qf0 QaA QtU QbX.
  Theorem Yhm5 {F} (s t:state 64 F)ret hp fp sp src len:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->evaluate(YbBc,s)=(Some(panSem.Return ret),t) ->exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\ keyed_rows t p(w2n count)(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBo c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
injection Sl as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[YBf;panLang.Const(n2w 24)]]=Some args)in Args;cbn[extra.OPT_MMAP eval]in Args;destruct(eval bound YBf)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YBf=Some(ValWord n))by(unfold bound,YBf;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAE _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop YG7,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMa F(fun _=>False)access_loop)by(intros st fin val Q;exact(Ys8 access_loop eq_refl _ _ _ Q)).
destruct(YdO access_loop YG7 entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))by(unfold entry,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yac p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YI _ c0 _ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YBf=Some(ValWord count))by(unfold YBf in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbBb entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows&_&_&Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(De:Yrp entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold Yrp,descriptor in*;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(Yac p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count)Map P I Lst Ptr Ok De ltac:(lia)ltac:(rewrite Length;cbn;lia)ltac:(lia)Bnd ltac:(lia)ltac:(lia))as(Keys&_).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YG7 evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
pose proof(Yvs _ _ _ _ Done)as V.
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YBf=Some(ValWord count)).
{ unfold YBf in*;cbn[eval]in Cnt|- *;rewrite(QaN.Ybg(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn[YG7 eval extra.OPT_MMAP]in V;fold(eval finish YBf)in V;rewrite Pf,Nf in V;injection V as<-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia)ltac:(lia))as(k&W&K).
exists k;split;[|exact K].
change(memory end_(Yg1 p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(Yg1 p(n2w j)24));exact W.
Qed.
End QcGG.
Module QcGH.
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
Import Qam QN QT.
Open Scope N_scope.
Import QeM QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Qfj Qaa QQ Qdd QhC QZ.
Import Parameters SourceSemantics.
Import QVa Qdo Qax ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Q6Q Qa0Z QyP QbJj Qar QcGF.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:Yrp s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->Yrp t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YAm arr j 8)as(A0&A8).
assert(W0:w2n(YmG arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(YmG arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Yg1 p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbCB p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaH s hp fp sp ->YbD hp fp sp ->Yrp s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yko 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Yg1 p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(Yg1 p(n2w j)24+n2w 0)%w=memory s(Yg1 p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yko 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(Yhm4(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbC9(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaN.Ybg(strlit "lst")YBB eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhI(strlit "i")YBB 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbCB p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:Yrp u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbC3(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbC3(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXz QgI Qf0 QtU QbX QcGG QbJj Q1G QbY8.
  Lemma Yhm6 {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a/\w2n a+w2n m<=hi.
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfk3]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfk3))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(YgT _ _ _ R)as(a& ->);destruct(YgT _ _ _ S)as(b& ->).
pose proof(YlY _ _ _ _(Yvy s _ _ _ _ 16 A I)R)as W;change(memory s(YmG arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(YlY _ _ _ _(Yfk4 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAl p n val hi(YaAk p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YPm _ _ _ _ _ _ _ Body)as(_&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yvs _ _ _ _ Done)as V;cbn[eval extra.OPT_MMAP]in V;rewrite It in V;cbn in V;injection V as<-.
exists addr,size;split;[reflexivity|split;lia].
Qed.
Lemma Yhm7:FLOOKUP Yi(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yhm8:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbBc,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhm9 {F}(s t:state 64 F)hp fp sp tx arr kk cnt lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->Yrp s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YbCj,s)=(None,t) ->exists p count,Yl t tx 208=panSem.Word p/\Yl t tx 216=panSem.Word count/\ keyed_rows t p(w2n count)(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite Yhm7 in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(Yhm6 c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbC0(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(Yhn _ _ _ _ _ _ _ Body)as(vs2&pc2&ls2&sh2&ret2&mid2&last2&Args2&L2&Call2&Body2& ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yi)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite Yhm8 in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:Ya c2(strlit "p")a)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c2(strlit "len")m)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhm5 c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p&count& -> &Keys).
destruct(YbCR c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' &count' &ws&Eq&_&_&_& (next&_&_& (Hp1&_) &Rows)).
injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:Ya bound2(strlit "tx")tx)by(unfold bound2,bound,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCm bound2 last2 tx p count Tb Pair Body2)as(Base&Count&_&Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl&Rh).
pose proof(YgPI p(n2w j)ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply Yq;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply Yq;lia).
change(memory last2(Yg1 p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End QcGH.
Module QcGI.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QaB Qaa QQ QZ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qa7X Q1G.
Import Qr7 Qbe ProtectedGlobal QaN QU.
Import Q0P Qa7Z QaXd QaXc QaXe QbY9 QcGH QbY8 QyP.
  Lemma YhmA {F}(post last:state 64 F)ret tx tag next fp sp cell:mapped post ->Ya post(strlit "tx")tx ->Ya post(strlit "t")tag ->YaH post next fp sp ->YbD next fp sp ->w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(YaG YRk _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YRk eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YRk eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,YaH b q fp sp/\YbD q fp sp/\w2n next<=w2n q/\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(Ycq6 post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia)Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(YRk,post)=(None,post))by(apply(Ycq3 post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q&Q&Oq&Gq&Mb).
pose proof(YI _ _ _ _ Blob M)as Mb'.
destruct(YaG YZz _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YZz eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- destruct(YbD5 b z cell tx Mb' Tb Tagb ltac:(apply Out;lia)ltac:(apply Out;lia)Auth q fp sp Q Oq ltac:(lia))as(_&_&_&_&E);exact E.
- assert(SkipA:evaluate(YZz,b)=(None,b))by(apply(Ycq3 b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb'))as Cz.
destruct(YbCe z last tx ret cell ltac:(intros d D;apply Out;lia)Cz Tz Done)as(_&Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.
  Theorem YhmB {F}(pre post last:state 64 F)ret hp fp sp tx tag arr kk cnt lo hi:mapped pre ->YaH pre hp fp sp ->YbD hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->Ya pre(strlit "arr")arr ->Ya pre(strlit "k")kk ->Yrp pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YCk,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\YgPK last tx(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(YcqA pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val&Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(Ycq2 _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof Arm as Arm';unfold YCk in Arm';rewrite evaluate_eqn in Arm';cbn[evaluate_body eval]in Arm';rewrite Tag in Arm'.
cbn[ValWord asm.word_cmp]in Arm';rewrite(bool_decide_eq_false_2 _ Typed)in Arm'.
change(evaluate(YbCj,pre)=(None,post))in Arm'.
destruct(Yhm9 pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p&count&B&C&Keys).
destruct Table as(p0&n0&ws0&B0&N0&_&_&_& (next&Ptr&Ord& (Start&Pn) &Region)).
rewrite B in B0;injection B0 as<-;rewrite C in N0;injection N0 as<-.
pose proof(YI _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YCk eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(YhmA post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite Yq in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/d=216 ->Yl last tx d=Yl post tx d).
{ intros d D;unfold Yl;assert(Dd:d<224)by lia.
apply(YhmA post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite Yq by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !Yq in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as<-;rewrite C in Bn;injection Bn as<-.
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl&Rh).
pose proof(YgPI p(n2w j)ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End QcGI.
Module QcGJ.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaB QQ QZ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qa7X Q1G.
Import Qr7 Qbe ProtectedGlobal QU.
Import Q0P Qa7Z QaXc.
Import QbY9 QaX.
Local Opaque Yi.
Theorem YhmC {F}(pre post last:state 64 F)rv tx hp fp sp(P:word 64->Prop):mapped pre ->YaH pre hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")(n2w 0) ->Yl pre tx 208=panSem.Word(n2w 0) ->Yl pre tx 216=panSem.Word(n2w 0) ->evaluate(YCk,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->rv=ValWord tx/\YgPK last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(YCk,pre)=(None,pre)).
{ unfold YCk;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as<-;rewrite following_access in Run.
destruct(YaG YRk _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(S3:evaluate(YRk,pre)=(None,pre))by(apply(Ycq3 pre(n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as<-.
destruct(YaG YZz _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(S4:evaluate(YZz,pre)=(None,pre))by(apply(Ycq3 pre(n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as<-.
assert(Keep:forall k,k<288 ->rv=ValWord tx/\Yl last tx k=Yl pre tx k).
{ intros k K;refine(YbCe pre last tx rv(tx+n2w k)%w _(proj1 M)Tx Done).
Unshelve. intros d D E;apply(proj1(YdI tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R&B);destruct(Keep 216 ltac:(lia))as(_&Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists(n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold YaH;rewrite(YbD8 _ _ _ _(proj1 M)Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as<-;intros j J;change(j<0)in J;lia.
Qed.
End QcGJ.
Module QcGK.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qa5 QJ.
Local Opaque evaluate Yi.
Import QaC QaZ QaB Qaa QQ QfX Qaj Qbb QZ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qa7X Q1G QlY QyP Qb3w Q0m QcGE Qb3x QcGG QcGI QbY9 QcGH Qs9 QcA QaXf.
Example after_slices_shape:exists sh er ea rest2,after_slices=Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst"))) (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\ spine_framed(strlit "arr")YbCk(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbCk after_slices 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target YbCk[strlit "tx"]after_slices=Some(Seq YCk after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small YxM=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhmD {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
  Lemma YhmE {F}(pre post:state 64 F)tag:mapped pre ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->evaluate(YCk,pre)=(None,post) ->exists kk,Ya pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold YCk in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
cbn[ValWord asm.word_cmp]in Arm;rewrite(bool_decide_eq_false_2 _ Nz)in Arm.
change(evaluate(YbCj,pre)=(None,post))in Arm.
destruct(Yhn _ _ _ _ _ _ _ Arm)as(vs&pc&ls&sh&ret&mid&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yhm7 in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(YfI vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.
  Import QcGJ QbJw.
Theorem YhmF {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Yth small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YxM,s)=(Some(panSem.Return rv),t) ->exists(pre post last:state 64 F)tx hp fp sp,(forall off,off=208 \/off=216 ->Yl pre tx off=panSem.Word(n2w 0)) /\reached YxM s YCk pre/\mapped pre/\ Ya pre(strlit "tx")tx/\YaH pre hp fp sp/\YbD hp fp sp/\w2n tx+400<=w2n hp/\ evaluate(YCk,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\ Yx t=Yx last/\ exists arr(cnt:word 64),Ya pre(strlit "arr")arr/\Yrp pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\ w2n src+w2n n<=w2n hp/\9<=w2n cnt/\(forall kk,Ya pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(Yhlx s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)as(second&last&tx&h&cnt&fp&sp&Zero&R3&Body&Mem&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yac h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhh _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body)as(pre&last' &Path3&R&Slots3&End).
destruct(YcMy small Yenx YxM s after_slices second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfS _ _ _ _ _ Path3)as(z&Run&Same).
destruct(YeoB second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaH pre hp fp sp)by(unfold YaH in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
  destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfY8 _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhmD _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfY7(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
  assert(Dp:Yrp pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(YsJ _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
destruct(YaG YCk after_access pre last' rv eq_refl End)as(post&Arm&Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold Yl;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(YfkW second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate)ltac:(lia)Run)as(_&W).
rewrite(W(tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite Yq by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.
  Theorem YhmG {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Yth small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YxM,s)=(Some(panSem.Return rv),t) ->exists tx,rv=ValWord tx/\YgPK t tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(YhmF s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)as(pre&post&last&tx&hp&fp&sp&Zero&R&Mp&Tx&P&O&Before&Arm&Tail&Mem&arr&cnt&Ar&D&Hi&_&Kc).
destruct(YcqB _ _ Arm)as(tag&Tag);exists tx.
assert(K:rv=ValWord tx/\YgPK last tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(YhmC pre post last rv tx hp fp sp _ Mp P O Before Tx Tag(Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl))Arm Tail).
- destruct(YhmE pre post tag Mp Tag Nonzero Arm)as(kk&Id).
exact(YhmB pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n)Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(YgPM _ _ _ _ Mem(proj2 K))].
Qed.
End QcGK.
Module QcGL.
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
Import QN QT.
Open Scope N_scope.
Import Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX Qa7X QlY Q0m Qb3x Qs9 QbY.
  Theorem YhmH {F}(s t:state 64 F)rv src n:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(YxM,entry)=(Some(panSem.Return rv),finish) /\ mapped entry/\Yx entry=Yx s/\Yx t=Yx finish/\ Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\Yth small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yi)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YxM,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
pose proof(YcMv small Yenx caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(evaluate(YxM,set_locals _(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
    End QcGL.
Module QcGM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX.
Import extra.
Import asm.
Import lemmas.
Import QaI QcG5 QP4 QcG9 Qan.
Import QcGA QcG6 QcG4 QcGL QcGK QbY9 QQG Qaj QqB Qcb QB1 Qbk.
Theorem YhmI {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdC iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->YvE en bs(Yej2 tx)) /\ YgPK en tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(YcpN start en M R)as(u&At&Edge&G&Mem&Dom&I).
destruct(Yhli start u M At)as(iter&ls&rv&last&Site&Path&Enter&Run&Tx&Gu&Mu&_).
assert(Time:lower<=clock iter)by(pose proof(Yas _ _ _ _ Path);pose proof(YBG _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr&n&j&pl&hp&Arr&Id&J&Rows& (old&fp&sp&Ap&O) &H&Fit).
pose proof(proj1 Ap)as Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs&Args&Look&Tick);destruct(Yhlh iter arr n j pl vs Arr Id J Rows Args)as(src&len& -> &End).
pose proof(Yhlo iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(QcG4.Yhlb(dec_clock iter)_ _ _ _ _ src len Fn Look)as(Ps&Ls).
destruct(YhmH(set_locals ls(dec_clock iter))last rv src len Mi Ps Ls Run)as(rlp&finish&Dec&Mr&MG0&MG1&P&L&Good).
assert(A:YaH rlp old fp sp)by(unfold YaH;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(YhmG rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia)Dec)as(out& -> &K).
pose proof(Yhln u en out(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Etx.
unfold Ya in Name,Etx;rewrite Etx in Name;injection Name as<-.
assert(EndMG:Yx en=Yx last)by(unfold Yx;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(YgPM finish en out _(eq_trans EndMG MG1)K)as(Widths&Keys).
assert(Ar:YZ(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(Yhle(set_locals ls(dec_clock iter))last(ValWord out)src len old Mi Ar Ps Ls(proj1 Ap)ltac:(lia)Run)as(_&Eq&_);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(Yej3 iter en bs payload rows count bo array c old Catalog(proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(YcqR(set_locals ls(dec_clock iter))last old fp sp(ValWord old)a Mi Ap O Hi Run)as(next&_&_&_&Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key&Word&Bnd);exists key;split;[exact Word|split;lia].
Qed.
End QcGM.
Module QcGN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import asm.
Import lemmas.
Import Qan.
Import QbY9 QQG QqB Qcb QcGM.
Theorem YhmJ {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdC iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->YvE en bs(Yej2 tx)) /\ YgPK en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(YhmI start en lower tx M R Cut Input Name)as(Origin&Width&Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key&Word&Low&High);exists key;auto.
Qed.
Theorem YhmK {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->Ya en(strlit "tx")tx ->YgPK en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(YhmJ start en lower tx M R Cut Input Name)).
Qed.
End QcGN.
Module QcGO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qai QQ QG QN QJ Qae QaT Qat Qau Qas Qcx Qab Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Qcb Qc4 Qlf QqB.
Definition YhmL(base top b:word 64)(bytes:N):=b=base/\bytes=w2n top-w2n base.
Theorem YhmM {F}(start pre m:state 64 F)lower bs pl rows n bo arr c base tx log buf:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->YvE pre bs(Yej2 base) ->88<=w2n base ->(forall hp,Yn pre hp ->w2n base+400<=w2n hp) ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcQ bs pl rows n bo arr tx log buf(YhmL base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(Yeiy start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_&_);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes[-> ->];unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len[-> ->]Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I];unfold YU.
+right;exact(Sep tx old Bind Ready r I addr len Seg).
+left;pose proof(New r I addr len Seg);lia.
Qed.
End QcGO.
Module QcGP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QPM QaP Qab Qai QvP Qh5.
Import alignment.
Import QoN QQG QcGB QcGC QcGN QcGO Qc4 QK0 Qcx Qas.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(YgP first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem YhmN en m decoded ts log buf: (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->lower<=clock en ->Ya en(strlit "tx")decoded ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->Ya6 m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->YcQ bs pl rows n bo arr ts log buf(YhmL decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(Yhls start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)as(obj&key&End& (Tx&Cell&K&Floor&h&fp&sp&Ap&Ord&Room) &_).
unfold Ya in Name,Tx;rewrite Name in Tx;injection Tx as<-.
destruct(YhmJ start en lower decoded M At Cut Input Name)as((it&Seen&Time&Blocks) &_).
destruct(Yhlr start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_& [_ Catalog] &_).
destruct(YewM start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_& [_ Current] &_).
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
apply(YhmM start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh(Current ws eq_refl) (Blocks bo arr pl rows n bs ws(Catalog ws eq_refl))).
- change(2701132496<=w2n decoded)in Floor;lia.
- intros hp H;unfold Yn in H;rewrite(proj1 Ap)in H;injection H as<-;exact Room.
- exact Group.
Qed.
End Guarded.
End QcGP.
Module QcGQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO QN QJ QcC QaT Qat Qas Qcx Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Import QUt QhN.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Qlf Q2a.
Lemma YhmO {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya6 s bs pl rows n bo arr tx log builder ->YIZ s bs pl rows n bo arr tx log builder ->Yql s bs bo arr.
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&ND&Gr&Range)Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(Yv9 s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _(or_introl I))b len Seg).
Qed.
Definition YhmP(extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=extra b len \/ (b=bo/\len=Yds bo arr).
Lemma YhmQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcQ bs pl rows n bo arr tx log buf extra s ->w2n bo<=w2n arr ->YIZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcQ bs pl rows n bo arr tx log buf(YhmP extra bo arr)s.
Proof.
intros(G&Bounds&Apart)Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_&Fits&Sep).
split;[exact G|split].
- intros h H b len[I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k[Q|Q]Seg; [exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End QcGQ.
Module QcGR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO QN QJ QaT Qat Qas Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q65.
Local Abbreviation price:= (YfK "price").
Import Q8p QcGO Qlf QbY.
Definition YhmR bs pl rows n bo arr ts log buf decoded b len:=Yqs bs pl rows n bo arr ts log buf b len \/YhmL decoded ts b len.
Lemma YhmS {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:YcQ bs pl rows n bo arr ts log buf(YhmL decoded ts)s ->YcQ bs pl rows n bo arr ts log buf(YhmR bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G&Range&Sep).
destruct(YelL s bs pl rows n bo arr ts log buf G)as(_&RangeH&SepH).
split;[exact G|split].
- intros h H b len[I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k[A|A]; [exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.
Import Q9O QcGQ.
Definition YhmT bs pl rows n bo arr ts log buf decoded:=YhmP(YhmR bs pl rows n bo arr ts log buf decoded)bo arr.
End QcGR.
Module QcGS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QkC QET Qh5 Q65.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG Qb3L Qb3O QbYG QXD QcFK QcFy QcGR QcFD.
Theorem YhmU input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:let reg:=Yn0(YhmT bs pl rows n bo arr ts log buf decoded)key in let small:=Yn0(Yqs bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path Yfk YeH e Ygv p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->query_owned reg key ->YcQ bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcQ bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->YiH ts storage p ->YcQ bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YD b len a ->w2n bo<=w2n a ->w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len[[[[_ H]|[->_]]|[->_]]|[->_]];lia).
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;split;[apply Qio.active_key_region|exact H]. }
destruct(YemC input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcQ bs pl rows n bo arr ts log buf reg en)by(change(YcQ bs pl rows n bo arr ts log buf reg(Yj en));rewrite InFrame;exact L).
assert(Lse:YcQ bs pl rows n bo arr ts log buf small en)by(change(YcQ bs pl rows n bo arr ts log buf small(Yj en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhlQ input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YiH ts storage en)by(change(YiH ts storage(Yj en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcQ bs pl rows n bo arr ts log buf reg bound)by(change(YcQ bs pl rows n bo arr ts log buf reg(Yj bound));rewrite OutFrame;exact Lz).
assert(Eb:YiH ts storage bound)by(change(YiH ts storage(Yj bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YemD input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Ygv p)Edge)Seen)as Rq.
destruct(Y0v start p lower bo M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(J0&_);rewrite J in J0;injection J0 as<-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb))))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(Yj bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcGS.
Module QcGT.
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
Import QJ QaM QaX QbY9 QhC QN QT QZ Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition YhmV {F}(s:state 64 F) (tx top:word 64) :=w2n tx+400<=w2n top/\ forall p n,Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(Yg1 p(n2w j)24)+8<=w2n top.
Lemma YhmW {F}(s:state 64 F)tx top P:Yn s top ->w2n tx+400<=w2n top ->YgPK s tx P ->YhmV s tx top.
Proof.
intros Hp Fit(L&_);split;[exact Fit|].
intros p n B C j J;destruct(YgPL s tx p n j L B C J)as(h&fp&sp& (H&_) &_&_&End).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact End.
Qed.
Lemma YhmX {F}(s t:state 64 F)tx top:YhmV s tx top -> (forall d,d=208 \/d=216 ->Yl t tx d=Yl s tx d) ->YhmV t tx top.
Proof.
intros(Fit&Bound)Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208(or_introl eq_refl))in B;rewrite(Same 216(or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End QcGT.
Module QcGU.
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
Import QJ QaM QaX Qar QbY9 QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcGT Q1G QWx.
Lemma YhmY {F}(s t:state 64 F)decoded top next fp sp P:YgPK s decoded P ->Yn s top ->YaH t next fp sp ->YbD next fp sp ->w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YgPK t decoded P/\YhmV t decoded top.
Proof.
intros(L&Keys)Hp At Ord Grow Words.
pose proof L as(p&n&widths&B&Count&Len&Sum&Stored& (h&f&st&Ap&_&Fit&Bound) &Above).
unfold Yn in Hp;rewrite(proj1 Ap)in Hp;injection Hp as<-.
assert(Header:forall d,d<=216 ->Yl t decoded d=Yl s decoded d).
{ intros d H;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(Ymu p(n2w j))=memory s(Ymu p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+eapply YbCl;[exact Stored|intros j J;apply Width;lia].
+split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key&Cell&K);exists key;split;[|exact K].
destruct(YgPL s decoded q count j L Q N J)as(h' &_&_& (H&_) &_&Lo&Hi).
rewrite(proj1 Ap)in H;injection H as<-;rewrite Words by lia;exact Cell.
- apply(YhmX s t decoded h(YhmW s decoded h P(proj1 Ap)Fit(conj L Keys))).
intros d[->| ->];apply Header;lia.
Qed.
End QcGU.
Module QcGV.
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
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc QbY QaX QKG.
Local Example transaction_environment_observer:forallb(YaD Yfk Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhmZ {F}(start e:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YeH e ->lower<=clock e ->YZ e.
Proof.
intros M B U P At Cut.
refine(Yld Yfk start e YeH lower transaction_environment_observer env_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcGV.
Module QcGW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QN QJ QcC QaT Qat Qas Qcx Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QET Qh5 QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QbY.
Local Example environment_path_slots:first_before(YfK "price")Yfk(Ydv false)=Some Ygv/\ spine_slot Yfk(strlit "tx")(Ydv false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QUt QcC.
Definition Yhma {F}(s:state 64 F)bs pl rows n bo arr:=forall tx log buf,Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Lemma Yhmb {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhma s bs pl rows n bo arr.
Proof.
intros(h&old&fresh&_&_&_&_&_&_&Ts&Bl&Tr&_&Gr&_)Gap tx' log' buf' (h' &os&fs&_&_&_&_&_&_&Ts' &_)top xs ys B T G.
rewrite Ts in Ts';injection Ts' as<-.
destruct(Yrs s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End QcGW.
Module QcGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qae QN QT QU QQ Qac QJ QbY QaX QPM QaP Qab QvP Qh5 Qb1J Qmv Qb1N Qaf Qb1M Qb1b Qaq Qb1K QFu Qb2Y QbK Qbf QaM Qb1c Qbl.
Import alignment.
Import Qb2Z.
Import SiteTracker Qc0 Qfm Qav Qs5 Qad QbK Qdx Qag QaQ QcB Qr7 Qbe Qan.
Import Qb1Z Qb2a QCB Qb2d Qb2b Qb2c Qaj Qb1M Qb1J Qb2Y Qbf Qbl QFu Qb1K Qb1N Qb1c Qb1b QaM QdC Qdc.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaH Qaj.
Import asm.
Import Qaf QU QiB QaM QaX Qa2 Qa7 Qad Qaj Qbe QQ QbX.
Import lemmas.
Import Qg2 QtU Qbl Qpy QiP Qag Qf0 Qac QaQ QcB Q29 Qan QU QaGM.
Import SiteTracker QxC Qe0 QsI Qb1Z Qb1N Qb1a Qbg.
Import Qb1b QFu QdC Qae Qb1c QbK Qb1d Qb2Z Qb2a Qb2b Qb2c Qmv QCB QET Qh5 Qb1J Qb1M.
Import extra.
Import QJ Qav QQ QaX QU QN QT Qad Qac Qaq Qaf Qaj Qan QcB Qmv Qae Qh5 Qb1c QFu QaM Qbl Qbg Qb3G Qb3H Qb3E Qag Qb1K Qb1M.
Import Qb2z Qb2b Qb2d Qb2a Qb2Z SiteTracker Q29 QeS Qc0 Qs9 Qb3x.
  Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Y72:=Eval vm_compute in before_mark YmK YwB.
Definition Yhmc:=Eval vm_compute in Yedw prefix_leaf YmK Y72.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition Yhmd(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition Yhme(x:varname)(sh:shape):bool:=(negb(word_local x) ||is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) ||Yhmd sh).
Example guest_store_good:forallb(YcMp Yhme)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhmf(v:exp 64):bool:=match v with|Var Local x=>word_local x|Op _ _|panLang.Const _=>true|panLang.Load One _=>true|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2) |_=>false end.
Definition Yhmg(q:prog 64):=match q with|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&Yhmf v|_=>false end.
Example listed_checks:forallb(Yedu prefix_leaf(fun f=>Yedq f||YekN f))(spine_pieces YmK Y72)=true/\ forallb(fun q=>negb(Yedt q) ||Yhmg q)Yhmc=true/\ forallb YefL Yhmc=true/\ excludes_site no_mark Y9v Y72=true/\fw[]Y72=true/\YFd Y72=true/\ excludes_site no_mark clean Y72=true/\ forallb(YaD Yhmg clean)(functions guestAst)=true/\ forallb(fun k=>forallb(Qag.entry_ok k YefD)(functions guestAst) &&keeps_key k YefD Y72)(map strlit["keccak_st";"keccak_pad"])=true/\ keeps_local(strlit "te")Y72&&nobind(strlit "te")Y72=true/\ filter Yeff Yhmc=[copy_site false;copy_site true] /\ first_mark YmK YwB=Some YkG/\ forallb YelF Yhmc=true/\decls_good Yhme Y72=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,Y72=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.
Lemma Yhmh(vs:list(panSem.v 64)):Yhmd(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.
Lemma Yhmi {F}(u:state 64 F)v val:Yth Yhme u ->Yhmf v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[Yhmf]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as<-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold Yhme in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One&_);destruct(one_val _ One)as(w& ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm&Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold Yhme in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_&Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(Yhmh vs Ph)as(w0&w1&rest& ->).
destruct(_<? _)%N in E;[|discriminate E];injection E as<-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as<-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;cbn;lia|discriminate E].
Qed.
Lemma Yhmj q:Yhmg q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v/\w2n c<193/\Yhmf v=true.
Proof.
intros T;unfold Yhmg in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm&Lt) &Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.
Import Qb2V.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:Yn t h.
Hypothesis Lt:w2n h<=w2n Yy.
Hypothesis Layout:Yb5 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:w2n YG<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:Yth Yhme t.
Local Abbreviation body:=Y72.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).
Lemma slot_same(u v:state 64 F):Yx v=Yx u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.
Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YOu _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y9v p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(Yy5 no_mark Y9v call_clean_calls _ _ _ _(YN _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y9v f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeI call_mark Y9v call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaR call_mark Y9v call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Y8 _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma listed_dest_fresh q f args u y:reached body t q u ->YJ q f args ->YeON f args=Some y ->memb y call_names=true ->exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yy.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->YeeZ f=true ->exists hp,Yn s hp/\w2n h<=w2n hp<=w2n Yy).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(Yqf Yeej body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Y8 _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YefJ body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.
Lemma listed_sponge q u:reached body t q u ->Yb5 u st pad YG.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yaf _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yaf _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbxU keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(YmD _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high); [exact(YI _ _ _ _ Run Mt)|apply YaS|exact Lt|exact Tail].
Qed.
Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhmg(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YOu _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(Yy5 no_mark clean clean_calls _ _ _ _(YN _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeI Yhmg clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaR Yhmg clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Y8 _ _ _ _ Lb))as Mk.
congruence.
Qed.
Lemma Yhmk q:Yhmg q=true -> (forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->w2n c<193 ->w2n te0+w2n c<dimword 64/\ (w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->Yez body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhmj q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(YjI _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:YAp(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))by(cbn[YAp];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(YaeY _ _ _ u te0 Off Tu)as A.
destruct(YcMy Yhme guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;exact Pu].
pose proof(Yhmi u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(Yenz _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(YekA _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.
Lemma Yhml q:Yhmg q=true ->Yez body t P q.
Proof.
intros Site;apply(Yhmk q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.
Lemma slot_memcpy q args:List.In q Yhmc ->YefL q=true ->YJ q(strlit "memcpy")args ->YcR body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeff q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeff Yhmc))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb1d.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(YefE u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yef8 map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(YefO _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold YefK in Sh;destruct(Yef6 d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:YeON(strlit "memcpy")(d::rest)=Some y)by(unfold YeON;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(YefF u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yefg u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.
Lemma slot_keccak q args:YefL q=true ->YJ q(strlit "keccak256")args ->YcR body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(YefE u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yef8 map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(YefO q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:YeON(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(YefG u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)ltac:(intros vs o Av N2;rewrite(YefP u y a1 a2 p vs o Ly Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.
Theorem Yhmm: (forall q,List.In q Yhmc ->Yhmg q=true ->Yez body t P q) ->spine_ok body t P YmK body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(Yedx body t P slot_same prefix_leaf _ YmK _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only Yedq q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(YdJ Yedq Yedr q Ro u v r(YN _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(Yedq f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YN _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(Yedr f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold YekN in Cal;destruct(YeeC f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f Yee3).
{ unfold YeeC in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[Yee3 map List.In];tauto. }
destruct(YeeB u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:Yeej q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[YelF]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(Yqf Yeej body t u q(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(YeeY u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem Yhmn a: (forall q,List.In q Yhmc ->Yhmg q=true ->Yez body t P q) ->caller_path YmK YkG a YwB t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(Yhmm Stores)as Ok.
apply(YefU body t P YmK ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto) (fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)YkG a _ t Path(reached_root _ _)Ok);reflexivity.
Qed.
Theorem Yhmo a:caller_path YmK YkG a YwB t ->memory a x=memory t x.
Proof. apply Yhmn;intros q _;apply Yhml. Qed.
End Slots.
End QcGX.
Module QcGY.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qdd Q3N Qdh QaK QZ.
Definition copy_count:prog 64:=Store(increment(strlit "te")(n2w 152))(YxT 280).
Definition Yhmp:prog 64:=Store(increment(strlit "te")(n2w 144))(YxT 272).
Definition Yhmq:exp 64:=Cmp asm.NotEqual(Var Local(strlit "issc"))(Const(n2w 0)).
Definition Yhmr:=If Yhmq(Seq Yhmp copy_count)Skip.
Definition Yhms:=match find_binding(strlit "issc")Yae with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Local Opaque Yi evaluate Yhms.
Lemma Yhmt {F} (s t:state 64 F)ret:evaluate(Yh guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->exists tag,eval s(YxT 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4)then n2w 1 else n2w 0).
Proof.
intro E;change(evaluate(Seq(If(Cmp asm.Equal(YxT 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1)))Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
fold(eval s(YxT 0))in E;destruct(eval s(YxT 0))as[[[tag]| |]|]eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn[asm.word_cmp ValWord]in E;destruct(decide(tag=n2w 4))as[->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s))with(evaluate(panLang.Return(Const(n2w 1)),s))in E.
rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false)by(destruct(bool_decide(tag=n2w 4))eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
Qed.
Lemma Yhmu {F} (s t:state 64 F):evaluate(copy_count,s)=(None,t) ->exists te count,Ya s(strlit "te")te/\eval s(YxT 280)=Some(ValWord count) /\Yl t te 152=panSem.Word count.
Proof.
intro E;destruct(Yvb _ _ _ _ E)as(v&V).
destruct(YgT _ _ _ V)as(count& ->).
destruct(FLOOKUP(locals s)(strlit "te"))as[[[te]| |]|]eqn:Te.
- pose proof(YbT _ _ _ _ _ _(Ybj s _ te(n2w 152)Te)V E)as(_&Store&_).
exists te,count;auto.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
Qed.
End QcGY.
Module QcGZ.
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
Import QJ QG QN QT QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaM.
Import alist.
Import QcGY QZ Qaj QagQ Q0P.
Lemma Yhmv {F}(s t:state 64 F)tx pc ls rt v:code s=Yi ->Ya s(strlit "tx")tx ->Yl s tx 0<>panSem.Word(n2w 4) ->QJ.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff(vs&Args&L&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(YdSa s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(T:Ya en(strlit "tx")tx)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhmt en t v Run)as(tag&Read& ->).
assert(Tag:Yl s tx 0=panSem.Word tag)by(exact(YbDA en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl en t _ C Run)).
Qed.
End QcGZ.
Module QcGa.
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
Import QU QcGX QcGY QcGZ Qca Qbl Qak QK1 SiteTracker Qe0 QkC QaM QQ QJ Qaf QZ QN Qs5 Qmv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhmw:=before_mark YmK Yhms.
Definition Yhmx:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")] (Seq Yhmr Yhmw).
Definition Yhmy(q:prog 64):bool:=match q with|panLang.Store dst _=>match YAp(strlit "te")dst with Some n=>n=?152|None=>false end|_=>false end.
Example listed_guard_sites:binding_before_sites(YfK "issc")Yhmy Y72=Some Yhmx/\ forallb(fun q=>negb(Yhmy q))(subs Yhmw)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhmz {F}(t:state 64 F):mapped t -> (forall s,caller_path(YfK "issc")Yhmx s Y72 t ->exists tx,Ya s(strlit "tx")tx/\Yl s tx 0<>panSem.Word(n2w 4)) ->forall u,~reached Y72 t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach Y72 t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find&NoLater).
destruct(YeYe _ _ _ _ t u _ Find Lex eq_refl)as(s&Path&Tail).
destruct(NonType s Path)as(tx&Name&Diff).
destruct(YmD _ _ _ _ _ _ _ _ Tail)as[(Bad&_)|(pc&ls&rt&val&z&Ent&Run&_&Way)];[discriminate Bad|].
pose proof(YN _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as C.
destruct(Yhmv s z tx pc ls rt val C Name Diff Ent Run)as(-> &_).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad&_)|[Inside|(last&_&Later)]];[discriminate Bad| |].
- destruct(YdNE _ _ _ _ _ _ Inside)as[(Bad&_)|(w&Guard&Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold Yhmq in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip(set_var(strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z))copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End QcGa.
Module QcGb.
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
Import QU QcGX QcGY QaM Qan QcB QQ Qae Qad Qaa Q29 Qmv Qs9 QZ QJ QN Qs5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhn0 q:=match q with|panLang.Store dst _=>match YAp(strlit "te")dst with|Some off=> (off+8<=?152) || (152<?off)|None=>true end|_=>true end.
Example listed_count_writers:filter(fun q=>Yhmg q&&negb(Yhn0 q))Yhmc=[copy_count].
Proof. vm_compute;reflexivity. Qed.
Theorem Yhn1 {F}(t a:state 64 F)h te st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->Ya t(strlit "te")te ->w2n YG<=w2n te ->w2n te+200<=w2n h ->Yth Yhme t ->(forall u,~reached Y72 t copy_count u) ->caller_path YmK YkG a YwB t ->Yl a te 152=Yl t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yq;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(Yhmn t h st pad x M H Lim Layout ltac:(lia)ltac:(lia)a);[|exact Path].
intros q InQ Site;destruct(Yhn0 q)eqn:Other.
- apply(Yhmk t te x M Te Good q Site);intros c v ->Size.
cbn[Yhn0 YAp]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhmg q&&negb(Yhn0 q))Yhmc)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _(No u At)).
Qed.
End QcGb.
Module QcGc.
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
Import QFu QS2 Qan QcB Qae Qad Qs9 QWQ QU QcGX Qak SiteTracker Qe0 QaM QQ QJ QZ QN Qmv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGa QcGb Q29.
Lemma Yhn2 {F} root(start:state 64 F)P early late p q:first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:first_before(YfK "issc")YmK Y72=Some Yhmx/\ spine_slot(YfK "issc")(strlit "tx")Y72=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhn3 {F}(t s:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->Yth Yhme t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->caller_path(YfK "issc")Yhmx s Y72 t ->Ya s(strlit "tx")tx/\Yl s tx 0=Yl t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find&Slots).
split;[unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path Slots);exact Tx|].
unfold Yl;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok Y72 t P YmK Y72).
{ apply(Yhmm t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(Yhmk t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(YeYn Y72 t P ltac:(intros u v Eq Pu;unfold P in*;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)_ _ _ _ _ Path(reached_root _ _)(Yhn2 _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem Yhn4 {F}(t a:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->Yth Yhme t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->Yl t tx 0<>panSem.Word(n2w 4) ->Yl t te 152=panSem.Word(n2w 0) ->caller_path YmK YkG a YwB t ->Yl a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(Yl t te 152);[apply(Yhn1 t a h te st pad M H Lim Lay Te ltac:(lia)Room Good);[|exact Path]|exact Zero].
apply(Yhmz t M);intros s Way.
destruct(Yhn3 t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name&Same).
exists tx;rewrite Same;auto.
Qed.
End QcGc.
Module QcGd.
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
Import QJ QN QT Qaf Qbl QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QS2 QQ Qaa QaZ QaM QY Qb3R Qk2 Qs1 Qb3x Qs9 QaO QbYC QKG Qak QbYE Q4f Qb3T QcA QbXp Qgj QvQ.
Definition Yhn5(e:exp 64):option N:=match vsize[]e with Some n=>Some n|None=>value_bound e end.
Lemma Yhn6 {F}(s:state 64 F)e v n:Yth YpF s ->Yhn5 e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold Yhn5 in Bound;destruct(vsize[]e)eqn:Static.
- injection Bound as<-;rewrite(Ydhe[]s e v n0 ltac:(intros x sh Bad;discriminate Bad)E Static);lia.
- rewrite Qs1.LENGTH_length;exact(Yd9q s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64) :option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>if mark p then None else match YemI key put with Some(off,e)=>match Yhn5 e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None|None=>None end|None=>None end|_=>None end end.
Theorem Yhn7 {F} n key limit mark p tail:bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,mapped s ->Yth YpF s ->Ya s key base ->w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\ locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(YemI key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(Yhn5 rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya5 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(YemJ _ _ _ _ Id)as ->.
destruct(Y4z _ _ _ _ Put)as(v&Val).
pose proof(Yhn6 s rhs v count Good Width Val)as Len.
destruct(Yeo0 s mid _ rhs(base+w)%w v M(Ybj s _ _ w K)Val Put)as(G&W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yq;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(Ybr _ _ _ _ Put))as L.
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
assert(Gm:Yth YpF mid)by(unfold Yth;rewrite L;exact Good).
destruct(IH _ Found mid cut base a(YI _ _ _ _ Put M)Gm Km High Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:bounded_record_prefix 6(strlit "te")152 YFu Yby6=Some YgPQ.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhn8 {F}(s u:state 64 F)te:mapped s ->Yth YpF s ->Ya s(strlit "te")te ->w2n te+152<dimword 64 ->caller_path YFu YoR u Yby6 s ->memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply Yq;lia).
destruct(YfS _ _ _ _ _ Path)as(cut&Run&Same).
destruct(Yhn7 _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia)Run)as(mid&Visit&Tail&_&_&Words).
destruct array_cut_shapes as(_&_&_&Find&_&_&Mark).
destruct(YemL _ _ _ _ Find mid cut Tail)as(at_array&last&Way&Rem&Mem&_).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as<-.
assert(C:code mid=Yi)by(exact(YN _ _(proj1 M)_ _ Visit)).
destruct environment_count_cut as(_&_&Check).
assert(No:Ybl5 YgPQ mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgOQ _ _ _ mid a _ _ _ _ C(YcTl _ _ mid a C No 8)Way(reached_root _ _)Check)as Word.
change(memory u a=memory s a);rewrite<-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qb2W Q29 QaX Qac QkC Qae Qad.
Theorem Yhn9 {F}(s u t:state 64 F)te array n:mapped s ->Yth YpF s ->Ya s(strlit "te")te ->w2n te+200<=w2n array ->caller_path YFu YoR u Yby6 s ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::Ybx6)YoR u YwB t ->memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit(q&b& [= <-] &Edge&Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(Ybxh u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply Yq;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))).
rewrite(YekF b t array(te+n2w 152)%w Mb Arr ltac:(lia)Build),Mem.
exact(Yhn8 s u te M Good Te ltac:(pose proof(w2n_lt array);lia)Path).
Qed.
Import QaNf QZ.
Example environment_allocation_sizes:decls_good YpF YeH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhnA {F}(e u t:state 64 F)te array n:mapped e ->Yth YpF e ->Yn e te ->aligned 3 te ->w2n te+200<=w2n array ->caller_path YFu YoR u YeH e ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::Ybx6)YoR u YwB t ->Yl t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(YSE YFu YoR u e(strlit "te")One(strlit "te_new") []Yby6 eq_refl Path)as(pc&ls&rt&val&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yal e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YcSW(set_locals ls(dec_clock e))z te val(proj1 M)Hp Al ltac:(pose proof(w2n_lt array);lia)Run)as(-> &Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in*end.
rewrite<-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as At.
pose proof(proj1(YcMy YpF guest_sizes_good _ _ _ _(proj1 M)environment_allocation_sizes Good At))as Gb.
assert(Tb:Ya b(strlit "te")te)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yl;rewrite(Yhn9 b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End QcGd.
Module QcGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak Qar QbY QaX QPM QY QaP Qab QaI Qai Qlf QvP Qh5 QqB QKG Qb1J Qmv Qb1N Qaf Qb1M Qaq Qb1K QFu QaM QkC Qb1c.
Import alignment.
Import Qb2Z Qaa.
Import SiteTracker Qc0 QdD Qeq Qav Qad Qdx Qag QaQ Qr7 Qbe Qan.
Import Qb1Z Qb2a QCB Qb2b Qb1M QkC Qb1J QFu Qb1K Qb1N Qb1c QaM Qdc QKG.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM QaX QZ Qa2 Qa7 Qar Qad Qaa Qbe QQ QbX.
Import lemmas.
Import QaO Qg2 QtU Qpy QY QiP Qag Qf0 QAG QhC Q88 Q9G Qac QaQ Q29 Qan Qaa QU Q4w.
Import SiteTracker QxC Qe0 QsI Qb1Z Qb1N Qbg.
Import QFu QG Qae Qb1c Qb2Z Qb2a Qb2b Qmv QKG QCB QET Qh5 Qb1J Qb1M QkC.
Import extra.
Import QG QJ QQ QU QN QT Qad Qac Qaq QdD Qaf QY QaI Qan Qae Qh5 Qb1c QFu QaM Qbg Qai Qb3B Qb3O QkC Qb3V Qb1K Qb1M Qcq.
Import Qb2z Qb2b Qb2a Qb2Z QSD SiteTracker Qc0.
Import Qb2t Qb2q QcGX QbYE QbYF QbXz Q9G Q88 QbXx Qb2f Qe3 QvK QbH Qce Qqp Qag Q4f Q29 QKG QaX QS2 QWQ Qav Qdc Qs9 Qak Qmv QhC Qb3c Qb3Q Qcc Qalh Qfd Qau QTd QiZ Qf7 QbY9 QaXe Qar QZ Qaa.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:first_before YFu YmK YeH=Some YoR/\ first_before(YfK "al_keys")YmK YoR=Some YwB/\ route_marks_off(binding_tail::Ybx6)(YfK "al_keys")YoR=true/\ spine_slot YmK(strlit "al_addrs")YwB=true/\spine_slot YmK(strlit "nal")YwB=true/\ spine_slot(YfK "al_keys")(strlit "te")YoR=true/\ check_marks[]YwB=true/\Yg8 YwB=true/\ excludes_site Ynb YF1 YwB=true/\ forallb(YaD(YfK "m")Qdc.writer_family)(functions guestAst)=true/\ YfK "m" YkG=true/\ keeps_key(strlit "heap_ptr")(fun _=>false)YXl=true/\ decls_good Yhme QG.entry_call=true/\ spine_slot YmK(strlit "nkeys")YwB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhnB {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Lemma YhnC {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[->Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm&Kd) &Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as<-.
+destruct(YvU _ _ _ _ _ _ Nm Path)as(mid&E&P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YhnB _ _ _ _ _ _ _ _ Nm Path)as(v&Ev&Sh&P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YSE _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&_&_&Edge&P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.
Definition YhnD(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc") |_=>false end.
Example array_alloc_closed:forallb(YaD YhnD Ynx)(functions guestAst)=true/\ forallb(YaD YhnD Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhnE {F}(start u:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoR u ->lower<=clock u ->Yn u hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C&I).
assert(A:YZ u).
{ refine(Yld YhnD start u YoR lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
Lemma YhnF {F}(a sn s1:state 64 F)mv tab:mapped a ->Yn a mv ->w2n mv<=w2n Yy ->reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab -> (forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yy/\ forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(YemH a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)Y3I bound Yvg sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]Y3I)a Y3I bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]Y3I ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yemd a bound(strlit "m")(strlit "msg_new")[]Y3I mv M H Lim eq_refl Diff Binds)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Run M)).
destruct(YemN 7(strlit "m")176(fun _=>false)Y3I Yvg message_stores_checked b sn mv Tail Mb ltac:(apply YaS)ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))as(Lsn&Gsn&_&_&Low).
unfold Yn in Htab;rewrite Gsn in Htab;change(Yn z tab)in Htab.
unfold Yn in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(Yejv mv(n2w 176));change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yn z top)in Top;unfold Yn in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YI6 20 32)YNE ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yemd sn s1(strlit "aa")(strlit "htab_new")(YI6 20 32)YNE tab Ms ltac:(unfold Yn;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split;[intros k Ka Km;rewrite E2,Yhx by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite Yhx by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Example loop_keeps:Qc0.keeps_local(strlit "al_addrs")YXl=true/\Qc0.keeps_local(strlit "nal")YXl=true/\ forallb(Qag.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YhnG {F}(u t:state 64 F)array n:code u=Yi ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::Ybx6)YoR u YwB t ->Yn t(Yac array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array/\Ya t(strlit "nal")(n2w n) /\ w2n array+(n+1)*8<=w2n(Yac array(n2w((n+1)*8))) /\w2n(Yac array(n2w((n+1)*8)))<=w2n Yy.
Proof.
intros C H Fit Nl Small(q&u1& [= <-] &Edge&Path).
destruct(Ybxh u u1 array n C H Fit Nl Small Edge)as(A&Room&Limit&_&G&L).
destruct loop_keeps as(Ka&Kn&Closed).
assert(Kloop:Qag.keeps_key(strlit "heap_ptr")(fun _=>false)YXl=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2&w1& [= <-] &E1&q3&w2& [= <-] &E2&q4&w3& [= <-] &E3&q5&w4& [= <-] &E4&_& ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[YbwY]=>destruct(Ybr _ _ _ _ S)as(L1&G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YoR u)Edge)E1)E2)E3)as Rst.
pose proof(YN _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YXl,?st)=(None,?fin)|- _=>pose proof(Yao(strlit "heap_ptr")(fun _=>false)Closed(YXl,st)Cst Kloop _ _ R)as Kh;pose proof(YeO(strlit "al_addrs")(YXl,st)Ka _ _ R(or_introl eq_refl))as La;pose proof(YeO(strlit "nal")(YXl,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yn;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yac array(n2w((n+1)*8)))));rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!Yhx by(unfold Ywy;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!Yhx by(unfold Ywy;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.
Lemma YhnH(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(Yg1 array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold Yg1;rewrite word_mul_n2w,Yq;lia. Qed.
  Definition YhnI {F}(u:state 64 F)(array:word 64):=exists n be key,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key/\ w2n key+27<=w2n array/\w2n YG<=w2n key/\ (0<n ->exists tx records,Ya u(strlit "tx")tx/\YVx u tx records array array n/\ Yl u tx 216=panSem.Word(n2w n) /\Ycq8 u tx).
  Theorem YhnJ {F}(start e a:state 64 F)lower mv tx:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yth Yhme start ->reached QG.entry_call start YeH e ->caller_path YmK YkG a YeH e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->Ya e(strlit "tx")tx ->YgPK e tx(fun k=>w2n YG<=w2n k) -> (forall u array,caller_path YFu YoR u YeH e ->Yn u array ->YhnI u array) ->warming_listed_rows a/\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YG<=w2n k).
destruct lr_checks as(F1&F2&Off&SlA&SlN&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&SlK).
destruct output_floor_checks as(_&Closed&_).
destruct(YxQ _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&ArrLo&_).
assert(Hu:Yn u array)by exact H.
destruct(YhnE start u lower array M B U Sv Ru Tu Hu)as(Al&Lim).
destruct(Inputs u array PE Hu)as(n&be&key&Nl&Small&Be&Cell&Low&BeneK&Rows).
  pose proof K as(L&_).
pose proof L as(p' &n' &ws&_&_&_&_&_& (hp&fp&sp&Ptr&Ok&Room&Region) &_).
assert(Band:YgPS e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YgPL e tx q nn j L Bq Bn J)as(hp' &fp' &sp' &Ptr' &_&_&Hi).
destruct Ptr as(Hp&_);destruct Ptr' as(Hp' &_);rewrite Hp in Hp';injection Hp' as<-;exact Hi. }
assert(He:exists h,Yn e h/\w2n hp<=w2n h/\w2n h<=w2n Yy).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_&Up&_);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YgPU start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu&Ku).
set(stop:=Yac array(n2w((n+1)*8))).
  destruct(YxQ _ _ _ _ _ _ _ PU F2)as(t&PUT&PTA).
pose proof(YhnC _ _ _ t YoR u Off address_array_route PUT)as Route.
destruct(YhnG u t array n Cu Hu Lim Nl Small Route)as(Ht&Aat&Nat&RoomS&LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx/\YVx u tx records array stop n/\keyed_rows u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&_).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as<-.
exists records;split;[exact Txu|split;[exact(YgOv u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208&_&_).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in*;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yac array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YQo t stop array(n+1) /\YgOo t array(n+1)P0).
{ destruct Rows' as[Z|(records&Txr&Ins&Kr)].
- exact(YgOu u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgOu u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded&Keyed).
  destruct(YgOl start u array M B Ru Hu)as(te0&Teu&TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YekU start e YwB t M B Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YcMy Yhme guest_store_good QG.entry_call start YwB t(proj1 M)Decls Gs Rt)as(Gt&_).
  assert(NoInit:forall q st args,reached YwB t q st ->YJ q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaR _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Ft:YkB(YlB(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Yom YwB t(w2n stop)(proj1 Mt)NoInit(YfK "m")ExM Marks Pure Ft YkG a(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ PTA SlN);exact Nat).
  assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(Yeku u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&Lw).
exact(Yeky u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k&Nkt&Kb);exists k;split;[unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
  intros sn s1 tab Rsn Edge Htab.
destruct(YhnF a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc&Room2&Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in*;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Bounded j J)as(SlotRoom&key0&Mt0&K27).
destruct(Keyed j J)as(k0&Mk&Pk).
rewrite Mt0 in Mk;injection Mk as<-.
set(slot:=Yg1 array(n2w j)8)in*.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply YhnH;change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YG)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(Yvy s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,Yg1;rewrite word_mul_n2w.
apply(Ydie array(j*8));[change(w2n YG)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(Yhmo t stop te0 YcZ YcY slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QcGe.
Module QcGf.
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
Import QFu QS2 Qan Qae Qad Qs9 QWQ QU QcGX Qak SiteTracker Qe0 QkC QaM QQ QY QJ QZ QN Qmv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGc QcGd QKG QcGe QbYF QbYE Qb2W Q4f QaX QbXx Qb2f Qfd QG Qai Qac Qmv Q29 Qs1 Qaq Qqp QdD SiteTracker Qav Qeq Qe3 Qdc QaI QT QJa.
Example count_pointer_slots:spine_slot YFu(strlit "te")Yby6=true/\ spine_slot(YfK "al_keys")(strlit "tx")YoR=true/\ spine_slot YmK(strlit "te")YwB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhnK {F}(e u:state 64 F)te:mapped e ->Yn e te ->caller_path YFu YoR u YeH e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YSE YFu YoR u e(strlit "te")One(strlit "te_new") []Yby6 eq_refl Path)as(pc&ls&rt&val&z& (vs&_&L&_) &Run&_&Tail).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yal e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QJa.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h&Name& -> &_).
change(Yn e h)in Name;unfold Yn in H,Name;rewrite H in Name;injection Name as<-.
unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhnL {F}(start e a:state 64 F)lower tx te:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yth YpF e ->Yth Yhme start ->reached QG.entry_call start YeH e ->caller_path YmK YkG a YeH e ->lower<=clock a ->Ya e(strlit "tx")tx ->Yn e te ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->Yl e tx 0<>panSem.Word(n2w 4) -> (forall u array,caller_path YFu YoR u YeH e ->Yn u array ->exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(YxQ _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(YxQ _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhnC _ _ _ t YoR u Off address_array_route PT)as Route.
destruct(Ybxk start u YoR M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhnE start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhnK e u te Me Hte PE)as Teu.
destruct(YgOl start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(Yby5 start e YeH M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yn in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yy)by exact Limit0.
pose proof(YhnA e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhnG u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yzk _ _ _ _ _ _ PT TxS),(Yzk _ _ _ _ _ _ PE QbYF.environment_tx_slot);exact Tx. }
assert(Head:Yl t tx 0=Yl e tx 0).
{ unfold Yl;rewrite(proj1 WORD_ADD_0).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybxh u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(YekF b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YgPT start e u tx te M Re PE Hte Old Hlim). }
pose proof(YekU start e YwB t M Base Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcMy Yhme guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yzk _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YwB t q st ->YJ q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaR _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yac array(n2w((n+1)*8)))in*.
assert(Ft:YkB(YlB(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Yom YwB t(w2n stop)(proj1 Mt)NoInit(YfK "m")ExM Marks Pure Ft YkG a(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
exact(Yhn4 t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
Qed.
End QcGf.
Module QcGg.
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
Import QG QJ QY QU Qak QWQ QS2 QkC QaM QaX Qan Qai Qar QaXe QbY9 QQ QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcGT QWx QcGU QbYF QcGM QbY7 QbY8 Q4w Q4f QKG QbXx QbYE QP1 Qcc Qav QQG QbY QiZ Qf7 Qbg Qaf Qad.
Local Example array_arena_exclusions:forallb(YaD YFu Ynx)(functions guestAst)=true/\ forallb(YaD YFu Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhnM {F}(start e u:state 64 F)hp array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YeH e ->caller_path YFu YoR u YeH e ->Yn e hp ->Yn u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YgOl start u array M B Ru A)as(te&Named&Order).
pose proof(YN _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YSE YFu _ u e(strlit "te")One(strlit "te_new") []Yby6 eq_refl Path)as(pc&ls&rt&rv&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yal e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(Yby8(set_locals ls(dec_clock e))z rv Ce Run)as(ptr&G& -> &_).
change(Yn e ptr)in G;unfold Yn in G;rewrite H in G;injection G as<-.
assert(Keep:spine_slot YFu(strlit "te")Yby6=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(Yzk _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaS _ _ _)in Named;injection Named as<-;exact Order.
Qed.
Lemma YhnN {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoR u ->lower<=clock u ->YZ u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A&I).
refine(Yld YFu start u YoR lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YhnO {F}(start pre e u:state 64 F)lower tx ts array:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start YeH e ->Ya e(strlit "tx")tx ->Ycq8 e tx ->YhmV e tx ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->caller_path YFu YoR u YeH e ->lower<=clock u ->Yn u array ->Ya u(strlit "tx")tx/\YgPK u tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx) /\ exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ (0<n ->exists records,Yl u tx 216=Word(n2w n) /\YVx u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(YhmI start pre lower tx M R Cut Input Named)as(_&Pre&Keys).
assert(Header:forall off,off<=216 ->Yl e tx off=Yl pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:YgPK e tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key&K&Span);exists key;split;[|exact Span].
destruct(YgPL pre tx q n j Pre Q N J)as(h&f&st& (Hh&_) &_&Lo&Hi).
unfold Yn in Hh;rewrite H in Hh;injection Hh as<-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YhnN start u lower M B U P Ru Time)as(h&fp&sp&Ap&Ord).
unfold Yn in A;rewrite(proj1 Ap)in A;injection A as<-.
pose proof Width as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
assert(Old:w2n old<=w2n Yy)by exact(proj1(proj2 OrdE)).
pose proof(YhnM start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(YhmY e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia) (fun a _ End=>YgPT start e u a old M Re Path(proj1 Ptr)End Old))as(Ku&_).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YgPH start u(proj1 M)Ru)as[Zero|(other&n&Name&Nal&Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as<-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(YgPJ u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records&Rows&Addr&Max&Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key&K&Low&High).
exists key;split;[exact K|lia].
Qed.
End QcGg.
Module QcGh.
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
Import QG QJ QU Qak QS2 QkC QaM QaX Qan QaI Qai QaXe QbY9 QQ QN QT Qaw Qah Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcGT QWx Q4f QKG QbYE QaI QQG QbY QiZ Qad QcGg QcGe QcGX QSD Qmv Qawh Qs9.
Lemma YhnP {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma YhnQ input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Yth Yhme(set_clock k s0).
Proof.
intros D;change(gl_map Yhme(locals s0));rewrite(YhnP _ _ _ D);apply YcMr.
Qed.
Definition YhnR {F}(s:state 64 F)(array:word 64):=exists be key,FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key/\ w2n YG<=w2n key/\w2n key+27<=w2n array.
Theorem YhnS {F}(start pre e a:state 64 F)lower tx ts:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start YeH e ->Ya e(strlit "tx")tx ->Ycq8 e tx ->YhmV e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path YmK YkG a YeH e ->lower<=clock a ->forall u array,caller_path YFu YoR u YeH e ->Yn u array ->YhnR u array ->YhnI u array/\Ycq8 u tx/\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be&key&Be&Key&Low&High).
destruct(YxQ _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other&Early&Tail).
pose proof(Y2P _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(YhnO start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)as(Name&K&n&Nal&Size&Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.
Theorem YhnT input ctxt s0 k pre e a lower tx ts mv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start YeH e ->Ya e(strlit "tx")tx ->YgPK e tx(fun key=>w2n YG<=w2n key) ->YhmV e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path YmK YkG a YeH e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy -> (forall u array,caller_path YFu YoR u YeH e ->Yn u array ->YhnR u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YFu YoR u YeH e ->Yn u array ->YhnI u array).
{ intros u array Ou Hp;exact(proj1(YhnS start pre e a lower tx ts M B U P Input At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(YhnJ start e a lower mv tx M B U P(YhnQ input ctxt s0 k D)Re Path Time Ha Limit Te Keys Inputs)as(Rows&Count);exact(conj Count Rows).
Qed.
End QcGh.
Module QcGi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qat Qas Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 QqO Q2a Q65 QcGP QcGO QoN Qlf Qc4 QQG QbY Q9O QXD QgG Qag QeA Qa6 QjP QcGB QbL QcGQ Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX.
Import Qb3K Qb3L Qb3O QgG QcFO Q9O QXD Qag QeA Qa6 QET QcFG QbXw Qr5 QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaI Qak QbY Qc4 Qae Qab Qnx Qh5 Qas Qe2 QaM.
Import Parameters.
Import Qe2 Qas QG QN QT QJ Qaf QQ QY Qae.
Import QET Qak Qnx Qc4 QaA Qdi Qai QcGR QcFa QcFZ QbL.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
  Lemma YhnU {F}(en mid:state 64 F):evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(YkD _ _ _ _ Fresh)as Positive.
destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.
  Theorem YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->Ya en(strlit "tx")decoded ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path price Ygv p(Ydv false)m ->lower<=clock p ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->exists key ts log buf dir floor,let regions:=Yn0(YhmT bs pl rows n bo arr ts log buf decoded)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\ YcQ bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\ FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\ query_owned(Yn0(Yqs bs pl rows n bo arr ts log buf)key)key/\ YcQ bs pl rows n bo arr ts log buf(Yn0(Yqs bs pl rows n bo arr ts log buf)key)p/\ Yn en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\ exists storage,w2n ts+72<=w2n storage/\YiH ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YewM start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YV6 start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yae en(Ydv false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeiz start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y3l start en m false lower bo arr pl rows n bs ws M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhmN start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia) (La _(YhmQ m bs pl rows n bo arr ts log buf _(YhmS m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(Ys3 start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yn in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")YdE Yae=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcGi.
Module QcGj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QhN QkC QET Qh5 QqO Q2a QWQ.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG.
Import QcGR QcGS Qb3d QaA QcGU QcGV QcGN QbY9 QcGT QhN Q2a QUt QVw QcGP QoN Qlf QQG QcGB QbL QcGQ QgG Qbd QaW QcF4 QS2 QET Qr5 QWQ QG QJ QN QT QU QQ QY Qaw Qah Qai QaI Qak QbY Qc4 QZ Qae Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QET Qak Qnx Qc4 QaA Qai QcGR QbL QcGW QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(YfK "price")Yfk(Ydv false)=Some Ygv/\ spine_slot Yfk(strlit "tx")(Ydv false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YhnW input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->Yhma e bs pl rows n bo arr/\Yql e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\ YW4 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgPK e decoded(fun key=>w2n YG<=w2n key) /\YhmV e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhmU input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yds bo arr) ->Yn0(YhmT bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YIZ e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhmb e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhmO e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yds bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YD,Yds;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YD;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yl;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(YhmZ start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
exact(YhmY en e decoded hp next ef esp _(YhmK start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
Theorem YhnX input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->YW4 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgPK e decoded(fun key=>w2n YG<=w2n key) /\YhmV e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(YhnW input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
End QcGj.
Module QcGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qb2N QXz QvP Q2F QET Q0Y Qb2O.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
End Pipeline.
End QcGk.
Module QcGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qb2N QXz QvP Q2F QET Q0Y Qb2P Qb2O.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
End Pipeline.
End QcGl.
Module QcGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG QtR QAV QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qb2N QXz QvP Q2F QET Q0Y Qb2O QcGl Qb2P Qb2Q.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
End Pipeline.
End QcGm.
Module QcGn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV QZ Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qh5 Qas QaM QET QvP Qlf Qb3r.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeYl bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\Yql s bs bo arr).
Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yl s bo 24).
End Stages.
End QcGn.
Module QcGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX.
Import extra.
Import QaVK Qhu.
Import asm.
Import lemmas.
Import QaP QPM QB1 Qhu QaVK Qaa.
Theorem YhnY {F}(s t:state 64 F)arr n pl hp fp sp rv:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n arr+16*n<=w2n hp ->YciR s arr n pl ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->YciR t arr n pl/\exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(YcqR s t hp fp sp rv a M Ptr Ord Low Run)as(endp&_&_&_&Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p&l&P&L&R);exists p,l;unfold Ynm in*;rewrite !Keep by(rewrite Yq by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(YcqR s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)as(next&P&O&Fit&_);exists next;auto.
Qed.
End QcGo.
Module QcGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaVK.
Import asm.
Import lemmas.
Import QaP QPM QaVK QQG Qaj.
Lemma YhnZ {F}(s t:state 64 F)arr n pl:Yx t=Yx s ->YevQ s arr n pl ->YevQ t arr n pl.
Proof.
intros E(Rows&hp&H& (h&fp&sp&Ptr&Ord) &Pl&Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold YciR in*;rewrite Mem;exact Rows|exists hp;split;[unfold Yn;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End QcGp.
Module QcGq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QQ QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP.
Open Scope N_scope.
Import QaQ Qb9 QaM QaX.
Import extra.
Import ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QCl Quj Qaw QaYF QaQ QgG QPM Qv0 QahB Qcc Qbd Qav Qdc.
Local Example loop_after_output: (forallb(cut_entry YiI YcpD YwV)(functions guestAst)=true/\ YfA YiI YcpD YwV QG.entry_call=true/\ YfA YiI YcpD YwV Yeb=false/\ forallb(YaD YcpD Qdc.writer_family)(functions guestAst)=true/\ excludes_site YcpD Qdc.writer_family Yup=true/\ forallb(YaD YcpD YRp)(functions guestAst)=true/\excludes_site YcpD YRp Yq9=true/\ YcpD Yaq=false/\YcpD(Seq Yq9 Ytm)=false/\YcpD Yeb=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhna input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yeb head ->lower<=clock head ->exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\ w2n bs+80<=w2n bo/\w2n bo+88<=w2n hp/\Yn head hp/\YZ head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
destruct(YS9 _ _ start head lower loop_after_output M B U P At Cut)as(bo&out&Bo&Out&H&Path).
destruct(YdVn input ctxt s0 k out bo D M Out H)as(bs&Before&Stable).
destruct(YdIy _ _ start head lower loop_after_output M B U P At Cut)as(bo' &hp&E&Hp&Gap&Limit).
rewrite Bo in E;injection E as<-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(Yld YcpD start head Yeb lower);try eassumption;try reflexivity.
Qed.
End QcGq.
Module QcGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaI QaP.
Open Scope N_scope.
Import QaQ QaZ QaM QaX QU.
Import extra.
Import Qag QnI ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QCl Quj Qaw QaYF QaQ Qbw QdK Qaf QgP Qb6N QfS Qb6P QQG Qb6Q Qb6R.
Theorem Yhnb input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YevR t ->YevL start lower ->exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\YevW start arr(w2n count)pl/\Ya t(strlit "pl")pl/\ Yl t pl 32=Word arr/\Ya t(strlit "ntx")count/\YevQ t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YeX _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s&Visit&Path).
destruct(YevP input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia)Visit Calls)as(pl&bs&n&Pl&Ntx&Front&Small&Block&Floor&Count&Rows).
destruct(YevH start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' &N' &C' &R&hp&Ptr&Low&High).
pose proof R as(Room&arr&cnt&A&L&Bound&Order&Size&Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yaf _ _(proj1 QnI.block_pointer_after_init)Yhd s _ t(YN _ _(proj1 M)_ _ Visit)eq_refl(YdD _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qb6R.YevV start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcGr.
Module QcGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaVK.
Import asm.
Import lemmas.
Import QaP QPM QaVK QcGo QQG Qay Qao QcGp.
Theorem Yhnc {F}(start s t:state 64 F)arr n pl:mapped start ->reached QG.entry_call start YdC s ->evaluate(YdC,s)=(None,t) ->YevQ s arr n pl -> (forall en z ret,reached YdC s Yae en ->evaluate(Yae,en)=(Some(panSem.Return ret),z) ->YevQ en arr n pl ->YciR z arr n pl) ->YciR t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yaz YA YdC s)as(k&Work).
destruct(YaiA s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&ret&dc&pc&D&_&_&Dom&Code&Begin&Mid&End&Exec&_&_&Visit&_).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold YciR;rewrite Same;fold(YciR z arr n pl).
apply(Process en z ret Visit Exec), (YhnZ dz en _ _ _ Mid).
destruct(YhnZ s d arr n pl Begin Inp)as(Rows&h&Hp& (hp&fp&sp&Ptr&Ord) &Below&Fit).
unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(YhnY d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After&next&P&O&Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcGs.
Module QcGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import QaTx Qda.
Import asm.
Import lemmas.
Import QaP QPM QQG QaI Qb6R Qb6P Qb6Q Qbw Qai QaTx.
Import SourceSemantics.
Import QcGr ProtectedGlobal.
Import QaQ Qb6T Qgn QdZ.
Local Lemma timed_pointer_block input ctxt s0 k init lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Seq Yeb Yfs)init ->lower<=clock init ->YevL start lower ->exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yis start pl/\Ybe start pl/\YevW start arr(w2n count)pl/\Ya init(strlit "ptxs")arr/\Ya init(strlit "ntx")count/\YevQ init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _ transaction_pointer_path C Visit)as(s&At&Path).
destruct(Yhnb input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia)At Calls)as(pl&arr&count&bs&Bs&PlFit&Size&Order&Track&Pl&Cell&Num&Table).
assert(Time:lower<=clock s)by(pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia).
pose proof(Yeva input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(Yevb input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p&mid& [= <-] &E1&q&last& [= <-] &E2&_& <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v|- _=>assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);pose proof(Ycgf s _ _ _ _ Addr Cell Read)as ->end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len+8<=w2n bs.
End QcGt.
Module QcGu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX.
Import extra.
Import asm.
Import lemmas.
Import QaI QcG7 QQG QP4 QcG9 Qan.
Import QcGA.
Theorem Yhnd {F}(start en:state 64 F)lower(bs tx:word 64):mapped start ->reached QG.entry_call start Yae en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\ forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs) ->Ya en(strlit "tx")tx ->exists key,Yl en tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs) /\ forall hp,Yn en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(YcpN start en M R)as(u&At&Edge&G&Mem&_).
pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(Yhlk start u M At(fun iter Site To=>proj1(Input iter ltac:(pose proof(Yas _ _ _ _ To);lia)Site)))as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&K&Low&top&fp&sp&Ptr&Ord&Fit).
pose proof(Yhln u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as<-.
destruct(Input iter ltac:(pose proof(Yas _ _ _ _ To);lia)Site)as(Bd&Hi).
pose proof(Yhlo iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yl in*;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yn in H;rewrite G,(proj1 Ptr)in H;injection H as<-;exact Fit.
Qed.
End QcGu.
Module QcGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QaX QPM QaP Qab Qai QvP Qh5.
Import alignment.
Import QoN QQG Qan QcGB QcGt QcGu Qaa.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(YgP first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem Yhne en(e:state 64 F)tx ts: (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter) ->reached QG.entry_call start Yae en ->lower<=clock en ->Ya en(strlit "tx")tx ->Yn en ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->exists key,Yl e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd&Ceiling);split;[exact Bd|].
destruct(Yhlr start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_& [_ Catalog] &_).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(Yhnd start en lower bs tx M At Cut Span Named)as(key&Cell&Range&Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yl in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QcGv.
Module QcGw.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import QaB QbYL Q9n QgG Qag Qbw Qaw QH7 QGz QbXo Qan Qah QaI Qa6 QaE QbYJ QQ Qac Qai QJ Qqw QY QG Qbz Qae Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Import QnE QIu.
Theorem Yhnf input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae en ->lower<=clock en ->exists be bo key,(Yewl start lower ->YgPa start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yae en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YJp start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(Yas _ _ _ _ ToEn)as Te.
destruct(YgPZ input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdD _ _ _ _ _ Route)as ToInit;pose proof(Yas _ _ _ _ ToInit)as Ti.
destruct(YYp start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tb.
destruct(YYO input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed YpB=true ->reached YlK b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yaf _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YlK b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yaf _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yoq YlK=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YlK b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yoq YlK=true)R));exact BoB. }
assert(ToEnF:reached YlK b Yae en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).
destruct(YgOP input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(Yewo input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yewa start earlier initial M Init2 Init));subst earlier.
  assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")YdE YpB=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")YdE YpB=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key YdE YpB=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")YdE YpB=true)R)in N;exact(Jr log N).
Qed.
End QcGw.
Module QcGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qavb Qat Qc2 QbO Qbi QaT Qbm Qaz Qab QN QT QJ Qae Qavn Qa0 QaQ Qa9 Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbO Qc2 Qat Qa0 Qbi Qbm Qae Qa9 QhA QhJ QcM QT QJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Import lemmas.
Import QhI QbY QcM Qab QfS QhJ Qas QbO Qbi Qat Qaz.
Import alignment.
Import QK0 Qb6k.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yhng {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->forall item,List.In item(old++fresh) ->Yau(YewN bs bo)item.
  Theorem Yhnh {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):YcQ bs pl rows count bo arr tx log buf regions s ->Yhng s bs pl rows count bo arr tx log buf ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->YcQ bs pl rows count bo arr tx log buf(fun b n=>regions b n \/YewN bs bo b n)s.
Proof.
intros(Active&Ext&Apart)Gap Lo Room.
pose proof Active as(hp&old&fresh&H&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:YdP(YbE bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(unfold YdP,YbE,journal_output_regions,YLt;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.
  End QcGx.
Module QcGy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qai QQ QG QN QJ QaT Qat Qau Qaz Qas Qcx Qab Qc7 QaQ.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 Q2a Q8p QcGO Qlf Qc4 QbY Qcb Q9O QcGQ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QqB Qcb Qau Qat QJ QQ Qai Qak QbY Qab Qh5 Qlf Qaz QN QT Qc4 QaX QvP QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qavb Qat QaT Qaz Qab QN QT QJ QQ QG Qau Qavn Qc7 Qkt QaQ Qcx Qa9 Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qcx Qat Qa9 Qau QhA QT QJ QQ QaT Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import Qak QhI QbY Qab QfS Qas Qat Qaz Qau.
Import alignment.
Import Qcx QcGR QT6 QcGx Qlf QqB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
  Theorem Yhni {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->YkX pre bs bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhng m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(Yeiy start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YU;left;lia.
Qed.
  End QcGy.
Module QcGz.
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
Import Qb9 QkC Qe2 QU Qaw QKG Qan Qah QaI QaE QaM QQ QK0 Qb3L QcFK QcFD Q65 QVw Qb3O QXD QLG Qai QJ Qab QcFy QY Qau QbYG QG Qaz Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Theorem Yhnj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=Yn0(Yqs bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path Yfk YeH e Ygv p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key -> (forall b len,reg b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YE bs) ->reg(YE bs)64) ->query_owned reg key ->YcQ bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcQ bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->YiH ts storage p ->YcQ bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YD b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YemC input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcQ bs pl rows n bo arr ts log buf reg en)by(change(YcQ bs pl rows n bo arr ts log buf reg(Yj en));rewrite InFrame;exact L).
assert(Lse:YcQ bs pl rows n bo arr ts log buf small en)by(change(YcQ bs pl rows n bo arr ts log buf small(Yj en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhlQ input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YiH ts storage en)by(change(YiH ts storage(Yj en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcQ bs pl rows n bo arr ts log buf reg bound)by(change(YcQ bs pl rows n bo arr ts log buf reg(Yj bound));rewrite OutFrame;exact Lz).
assert(Eb:YiH ts storage bound)by(change(YiH ts storage(Yj bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YemD input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Ygv p)Edge)Seen)as Rq.
destruct(Y0v start p lower bo M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YD b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside)) (conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yj bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcGz.
Module QSy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QKG QS2 QaM Qaz Qr5 Qnx Qak QbY QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(YfK "price")Yfk(Ydv false)=Some Ygv.
Proof. vm_compute;reflexivity. Qed.
Import Qat QK0 QcC QqB.
Import List.
Lemma Yhnk {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcQ bs pl rows n bo arr ts log buf reg s ->YvE s bs(fun xs=>forall r,List.In r xs ->Yau reg r).
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(Yv9 s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.
Definition Yhnl {F}(s:state 64 F)(bs bo:word 64):=forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->let a:=(env+n2w 32)%w in w2n a+8<=w2n bo/\w2n(YE bs)+64<=w2n a/\ forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n a.
End QSy.
Module QcH0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import Qaw QT QaI.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO.
Import extra.
Import SiteTracker QbX.
Import QKG.
Import QcGA QcGf QcGh QcGe QcGg QcGX Qs1 Qs9 Qmv Qawh QcGP QoN QQG QcGB QS2 QET Qr5 QG QJ QN QT QU QQ QY Qaw Qah Qai QaI Qak QbY Qc4 QZ Qae Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QET Qak Qnx Qc4 Qai QcGj.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhnm input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->forall decoded,Ya e(strlit "tx")decoded ->Yl e decoded 152=Word(n2w 0) ->Yl e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(YhnX input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(_&tx&top&FirstName&Local&_&_&Keep&_&Size&_).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as<-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yq;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yq;pose proof(w2n_lt top);lia).
unfold Yl in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(Yhlq start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.
Theorem Yhnn input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->caller_path YmK YkG a YeH e ->lower<=clock a -> (forall decoded,Ya e(strlit "tx")decoded ->Yl e decoded 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(YhnX input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Different:Yl e tx 0<>panSem.Word(n2w 4)).
{ exact(Yhnm input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:Yth YpF start)by(change(gl_map YpF(locals s0));rewrite(YhnP _ _ _ D);apply YcMr).
pose proof(proj1(YcMy YpF guest_sizes_good QG.entry_call start YeH e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(YhnL start e a lower tx te M B U P Ge(YhnQ input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(YxQ _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(Y2P _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YhnO start en e u lower tx top array M B U P Input At ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
End QcH0.
Module QT2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QN QJ QaT Qat Qaz Qas Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal QFu.
Import QET Qh5.
Import extra.
Import SiteTracker QbX.
Import Qh5 Qr5 QvP QET Qmv QbY.
Import Qb3r QcGn QIT QSy.
Definition Yhno {F}(start site:state 64 F)bo arr pl rows n bs c:=YQi start site bo arr pl rows n bs c(YE bs) /\Yhnl site bs bo.
End QT2.
Module QcH1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qah Qai QQ QG QJ Qae QaT Qat Qas Qab QU Qad Qc7 QaQ.
Import panLang.
Import Qaw QT QaI.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO.
Import extra.
Import SiteTracker QbX.
Import QKG QXX Qb34 QcFS QvP QET Qb8 QSD Qmv Qb3d QIT QaE QcFV QcFW QdO QaT Qat Qc7 QaQ.
Import Qr5 QG QJ QT QU QQ Qaw Qah Qai QaI Qak QbY Qc4 Qcb Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import QcFa QSD Qas Qae QG QJ Qa5 QaI Qai QU QT QQ Qah QKG Qmv Qb3d Qad QIT Qg7 Qh5 Qcb.
Import words.
Import asm.
Import QT QJ QbY QQ Qai Qdc Qak QG.
Import alignment.
Import QPM QaP QaI QaX QWA QET Qnx Qc4 Qa5 QaM Qak.
Import Qad Qae QT QU QQ QG QJ Qak QbY QaX QPM QaP Qab QaI Qai QvP Qh5 Qcb QcFw QcFx QUX QoN QcFa.
Open Scope N_scope.
  Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) -> (forall pre mid e,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->Yhkk e bs pl rows n bo arr bo/\YW4 e/\Yg44 e bs/\Yhkm e lower) ->forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->YQi start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbO sc msg 152/\YbO sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YewM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YV6 start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(YhlP en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End QcH1.
Module QcH2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QaT Qat Qaz Qas Qab QaQ.
Import panLang.
Import Qaw QT QaI.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO.
Import extra.
Import SiteTracker QbX.
Import QKG.
Import Qb3d QcGW QcGX Qs9 Qmv QcGP QoN QQG QcGB QbL QET Qr5 QG QJ QN QT QQ Qaw Qah Qai QaI Qak QbY Qc4 Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ.
Import Qak Qnx Qc4 Qai.
Import Qr5 QvP QET Qmv Qb3d QcGW QoN QcGB QQG QbY QbL Qb3r QcGn QIT QcGt QcGv QcFW QcH0 QcGj QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhnp input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter) ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->forall en m e,reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->Yhma e bs pl rows n bo arr/\YW4 e/\Yg44 e bs/\Yhkm e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(YhnW input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&_).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Yhne start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key&Cell&Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(Yhnn input ctxt s0 k first en m e a lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QcH2.
Module QLe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q4i Qcb QG Qb8 QaiF Qcd QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qaz QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP QaoY.
Theorem Yhnq input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeFT input ctxt s0 k sys lower D Sys Cut U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YeT start b b'(proj1 M)At At')as<-.
destruct(YdtH input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YeT start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ym5 input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yx6 first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yl(Yj first)pl 48=Word rows/\Yl(Yj first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QLe.
Module QSB.
Import Qab QaM.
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
Import Parameters SourceSemantics.
Import Qvy QbYH Qb33 QeT Qag QnE Qqw QbY QaX QG QQ QN QT QJ QaI Qai Qac QgG QY Qaj.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd5 QdK Qe8 QTd Qaf Qdb.
Definition Yhnr(p:prog 64):=YewU p&&negb(YewT p).
Fixpoint history_tail_check(p:prog 64):bool:=if Yk8 p then true else match p with|Dec _ _ _ q=>history_tail_check q|Seq a b=>(YmY no_reads a||Yhnr a) &&history_tail_check b|_=>false end.
Example history_tail_checked:history_tail_check Yhd=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhns {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yx a=Yx b ->P a ->P b) -> (forall a u v,Yhnr a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Yk8 target fin p s ->history_tail_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn[history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code(reached_child _ _ _ _ _ _ Root(dec_run _ _ _ _ _ _ H0 H1)))as(Time&Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s(set_var k v s)eq_refl Init)].
- cbn[history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left&Tail).
destruct(IHWay Tail(eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root(seq_right_run _ _ _ _ H0)))as(Time&Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+eapply Same;[symmetry;exact(YgH _(@Yh3 F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem Yhnt input ctxt s0 k initial lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Seq Yeb Yfs)initial ->lower<=clock initial ->off+8<=88 ->exists b bret h hret,reached QG.entry_call start YlK b/\ follows_route YewQ YlK b(Seq Yeb Yfs)initial/\ evaluate(YjF,b)=(None,bret) /\reached YlK b Yja h/\ Yj h=Yj bret/\clock h<=clock bret/\evaluate(Ygk,h)=(None,hret) /\clock initial<=clock hret/\ (FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YLH start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtS _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path Yk8(Seq Yeb Yfs)initial(Seq YjF Yof)b)in Way.
destruct(YvU Yk8 _ initial b YjF Yof eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration Yk8 _ initial bret(strlit "lasth")One Ycu7(Seq YCB Yja)eq_refl Next)as(val&Arg&Valid&More).
destruct(YvU Yk8 _ initial _ YCB Yja eq_refl More)as(h&Hash&History).
change(caller_path Yk8(Seq Yeb Yfs)initial(Seq Ygk Yhd)h)in History.
destruct(YvU Yk8 _ initial h Ygk Yhd eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YlK b Yof bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YlK b Yja h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YlK b Yhd hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YCM(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yhns _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YN _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq YlK=true)R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(YewV p Class)as[->|[->|Bad]];[| |congruence].
+eapply YelZ;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+exact(YgPW input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QSB.
Module QcH3.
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
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qbr Qaj Qdx.
Import Qng Qaa QaV QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qcu QiB Qak QZ QT Qap Qai Qna Qaf QJ Qab QN QG Qdg Qil QiK QQ Qah Qac Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT Qah QaE QQ QbF Qac Qai Qaf Qaq QJ QY QN QG Qaz Qak QZ Qap Qbr QaG QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK Qaa QjF QaG QQ Qdx Qaj QG QJ Qaf QN QT Qaq QY QaV QVF Qap Qag Qcu QZ Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QN QaQ Qap QaG QaH FrameIterationWork QJ Qab.
Import QaD Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qak Qaq QaV Qac Qaj Qcu Qbr Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaf Qaw QaP Qah Qkz Qa3 QeG QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QN QJ Qaa Qaw Qah QZ QY Qab QHK QyN Qaq Qai Qdg Qaf Qag Qcu.
Import QaG Qaj Q8y FrameIterationWork QeG Qgp QaH Qap.
Import Relations.
Import Qbp Qai Qa3 FrameIterationWork QaG Qaa QeG Qa2 QY Qac QZ QaP QaH.
Import panSem.
Import Qbu Qap Qaa QZ Qa2 Qab.
Import lemmas.
Import QT QN QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ Qaa QkO Qf0.
Import alignment.
Import QtL Qcu QF7 Quj Qcs.
Import QPW QaG.
Import FrameIterationWork.
Import QAJ QoL.
Import Qai QT QN QQ QZ Qc9 Qap Qa2 Qpy Qa7 Qbr Qak Qaf Qac QY Qah Qaa QG QJ Qae.
Import Qag ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM QKr Qaq QCO.
Import Qbp.
Import finite_map alist.
Import QN QT QJ Qaf QPP QG QQh Qow Qaq Quj QbX QZ Qap Qak QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import QY Qa3 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF Qak.
Import Qa3 FrameIterationWork Qww QAw QZ QaP Qf0.
Import Qa2 Qgp.
Import Qaq Qaf Qdg ProtectedGlobal.
Import QY Qlc QiZ Qad QN QQ QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qdg Qum QbM.
Import Qee QR7 Qvr.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu QyS Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import Qcs Qjc QcG QaR Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN QaQ Qap.
Import Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ Qag ProtectedGlobal Qae Qad QY.
Import QaV Qak Qaq Qac Qaf.
Import Qaj Qvw PlacedSites.
Import Qye Qa7 Qc9 Qbr RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT Qjp QLE QbX QtK Qcu QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS QbO Qc2 Qas Qaz QfK QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QcM QhJ QaE Qa9 QmA QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ Qa6 QkH QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QaE QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QaD Qb3 Qc2 QbO QaR QeA Qa6 QEH.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qai QY Qbp Qow QaX QaG QgV QIY.
Import Q4G.
Import QAw.
Import FrameIterationWork QeG.
Import Qww Qc9.
Import ProtectedGlobal.
Import Qaj QaH Qaf QG Qah Qag Qcu Qaq QaV QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qak Qcs Qbr Qa2 Qkz Qbu Qaw QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe Qap QZ Qa7 Qaa QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Ql4.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF QaG.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import QoL Qfp Qgp Qa3 QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QaV Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qc9 Qbr Qap QF7 Qcu Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas QaD.
Import QmA Qc1 QkH Qjp QbO Qai.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Import Qa6 QQ QY QaX Qae Qad Qaq Qah QaT QG Qaw QZ Qaa Qac Qak Qaj QhI Qag QbY QcM Qab Qaz Qat QfS QhJ QaE Qa9 Qc2 Qb3 Qby.
Import Ast HostMemory.
Import QKr Qb3 Qae2.
Import Qc2 QbO Qhl.
Import QmA.
Import Qaz.
Import QaD QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qai Qha QgV Qkb QiP QaT Qa6 QaYQ QkH Qc1 Qjp.
Import QG QaM Qab QbF.
Import Qdg QaH Qaj Qaq Qae Qak Qdc Qlc QV0 QaR Qby Qad Qmv Qe0 Ql5 QY Qqb.
Import Qag QBh.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qaa QZ Qap QQ Qa7 QaG Qgp Qvj Qbe Qa2 Qarr QJ Qaf Qac Qbr Qc9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qarr Qee Qe0 QbDl Qqb.
Import Qw2 QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5 Q85.
Import QhI QcM QfS QhJ.
Import Qpy QMs.
Import QoL.
Import QR6 Qvj.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import QbY.
Import QbM.
Import Q9v Qt5 Qazy Qazz.
Import Qjp.
Import Qc1 QmA.
Import QiP.
Import Qhl.
Import Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM.
Import Qr7 QeG Qww Qa3.
Import Q6g.
Import Q5r.
Import QKL QNI.
Import Qa6.
Import QiB Qb1H QcD7.
Import QbQw QkM.
Import Qad7.
Import QaN5 Q0u QzZ.
Import QAi Qcu QQt QRa Qbr Qaw QcG QbKo QkY Qgk Qby Qdg QaH QfF Qah Qai QfK Qaz QS7 QZJ.
Import Qdx QcK.
Import Qc2 QbO QaT.
Import QUI QfA Ql4 QyN Q4I QXd QbP1 QbF Qb04.
Import QaX Qa2 Qa7 QJZ Qaq.
Import QhA ProtectedGlobal.
Import QbX Qc9 QEs QaG QHK QbLt.
Import QpI SiteTracker.
Import QcDH Qbe Qas QbLI QVk QKD QaV Q8O Qaj Qjy Qwr QaE Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qaa Qdc QaM Qak Qh5 Qmv Q7E Qawt QaR QaD Qb3.
Import QfO Qb4T Qht QdO Qag Qaf Qac Qawp Qb52 Qat Qa9 Qae QJ QZ Qad QY Qab QQ QG QN QT QaQ Qb53.
Import Qb54 QlO QtS.
Import pan_commonProps.
Import Qaz QcM Qas Qc2 QfS QaE QiN QlO.
Import QbO.
Import QbLI QXd Q0l QSw.
Import QbP1 Qb04 QbNT.
Import QtS QfO QkY QfA QcK Qb12 Qb3z QkM Qb3 QaM.
Import ProtectedGlobal.
Import Qbe Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht QaD QaR Q7E Qw2 QZM.
Import QaT.
Import QVk Q4I QyN QnC Qb1Z Qaw QKD Qmv Qat Qa9 QbJX Qab QHK Qag Qcu QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qaf Qaq QY Qad Qac SiteTracker Qak Qae Qaa QZ.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qah Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qb7l.
Import Qa6 Q4I QVk QKD QyN QBo QaE QeA Qaw Qaz Qdc Qas.
Import QsI Qe0 SiteTracker.
Import QXd QpI QbK1 Q0l QSw QaD QaT Qc2 QbO Qb3 QZM Qat Qa9 Qmv Qb1Z QaM Qf0 QaMx QQ Qdx QaR QkY QfA QtS QfO Qht Qaa Qac Qah QZJ Qab Qb12 Qak QhA QaV QJ Qaf Qaq Qag Qcu QaQ QN Qaj QT.
Import ProtectedGlobal.
Import Qap QZ QG Qlc QcK QY Qad Qae QbNT.
Import HostMemory.
Import QbDC Qa3 QgI Qf0 Qr7.
Import Qe0.
Import Qjy.
Import Ql5 Qqb.
Import QkY QfA Qht QSw QKD QVk Qmv QaR QkM Qap.
Import QdO QbO QaT Qc2 Qat Qaz Qas Qab Qa9 Qr5 Q6A Qb3D.
Import QZM QQf Q7E QcDX Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import Q4I SiteTracker QyN.
Import Qagw.
Import QkH QmA QbNT.
Import Qaa.
Import QbKk Qdg Qlc QiZ Qgk.
Import Qdx Qaj QaCs QiB QbX QZ Qdc QaH Qa6 Qjp QT Qac QhI QaM Qag QaMx Qaw Qah QaQ QQ QZJ Qc1 Qai QarB Qaf QgV Qaq QJ QY QN Qae QaV QG Qak Qad QbKm.
Import Qap Q9K QaD Qb3 Qas QaT Qaa.
Import QhA.
Import Qdx Qab QaV QQ QG Qaf Qac Qby Qae QcG QaR QN QT ProtectedGlobal QcK.
Import Qad QtK QEr QEM QJ QY Qaq Qag QZ Qak Qjy Qaj Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIs Qak.
Import QhA Q8O Qaj QaV QcDi QyN.
Import SiteTracker.
Import QtS QfO Qht QbK1.
Import ProtectedGlobal.
Import Qr7 Qbe QaQ Qat Qa9 Qmv QG QT QN QJ Qaf QY QQ Qap Qby Qab QZ Qac Qad Qae Qaa.
Import Parameters.
Import QgV QcG QGI Qb4Z QJs QxM Qby Qb53 QfO QaR QaD Qas Qb3 Qac Qht QbKs QcDi QQ Qaf QT QN QZ QJ QG QY Qab QaM QaX QaE Qaa Qqb Qr7 Qae.
Import QiN QbX Qdv QkM.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 QaV Qad SiteTracker Qjy Qak Qaj QvR QkO Qc9 Qbr QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import QaV Q8O Qaq QyN QG Qaw QeQ QiZ Qai Qdc QT Qaa QaM QQ Qac Qab Qaf QJ QY Qae Qak Qad QN Qby.
Import QbK1 QcDf.
Import FunctionalExtensionality PropExtensionality.
Import QcDf.
Import Qdg QkY Qai QzZ QfF QaH QbX Qap QbQw Qgk QmA Qbe Qac QcM QhJ Q85 QbO Qc2 QaD QVk.
Import Qaq Qaw Qah Qaz QT Qag Qa6 QaE QQ Qaf QJ QY QN QG Qak Qad Qdv QcG Qb3 QaQ QBo QfK QeA QbNT.
Import QaT Qat Qby Qae Qaa QZ Qab QxM.
Import QcF1 QcE8 Q9N QcDy QcF2 QcF3.
Open Scope N_scope.
  Theorem Yhnu input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkT(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(YeaN p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached Ya4 en YcL(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in*.
assert(Same:Yx call=Yx p)by exact(eq_trans(Yg04 en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YID _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(YID _ _ _ _ AtP);reflexivity).
destruct Sc as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&Ix&B88&Pk&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yz2 p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call child 112 msg ActC(Ycr call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yl;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:Ytl call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr&L&Hh&A&B).
exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=YdZ raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfjk call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc ScanC Own Rd RecC Run)as(written&second&stop2&head&last&te&ben&auths&count&r2&CutBody).
pose proof CutBody as(H&Base&Order&St&New&Sg&Fg&Site&Ev&Good&Clock&End&_&_&_&_&Wh&Sh&_).
assert(Pcall:Yv3 call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(YfpU s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh&aa&Hh&Alh&Limh&_).
pose proof(Yhhh call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start Yg9 head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(YfpH call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base(Yfh4 head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pcall)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yn in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(YfvA input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw&_&_&_&Hw&_&_&W1&W2&W3&W4&W5&_).
pose proof(Yne _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YFx p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
destruct(YyF input ctxt s0 k st YcL call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y90 key ->reached Yev st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yaf _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yy)by lia.
pose proof(Yk3 bs BsH9)as KLo.
destruct(Yyj start st M(Yaa _ _ _ D)Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(JNames:forall hs,lreach Yg9 head Yjr hs ->forall p0 u,reached Yjr hs p0 u ->YbC u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(Y8 _ _ _ _ LexH))R0)as Full.
unfold YbC;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(Yne _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
assert(KHi:w2n(YE bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yg41 start p(proj1 M)AtP)as(o0&ls0&rt0&child0&t0&m0&Ro&Enter0&Run0&Ep&_).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y3K input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_&Lay0).
pose proof Lay0 as(_&Ev0&_).
pose proof Act as Act0;unfold YF in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(Ycvj input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys Yev st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yev st p0 u ->FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yy).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq&os0&fs0&ws0&Hq&Alq&Limq&BsTx&TxF&FM&MF&FH&Gbs&_).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhit _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached Yg9 head q u ->YF u child).
{ intros q u Rq;pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold YF;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YFx call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:Ydl call tx)by exact(YhkL p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:Ydl head tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(Yne _ hp0 written Hp0 H)as E0;subst hp0.
apply(YHz call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Yfh4 head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0&aa0&Hh0&Alh0&Limh0&_).
assert(SubA:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(YhiG head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(YhkK input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_&Plast&_).
exact(YfpU last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QcH3.
Module QcH4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qai QQ QG QN QJ Qae QaT Qat Qaz Qas Qab QU Qad Qc7 QaQ.
Import panLang.
Import QT.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QET Qh5 QqO.
Import extra.
Import SiteTracker QbX.
Import QKG QXX Qb34 QcFS QvP QET Qb8 QSD Qmv Qb3d QIT QaE QcFW QdO Qan QaT Qat Qaz Qc7 QaQ.
Import Qr5 QG QJ QN QT QU QQ Qai Qak QbY Qc4 Qcb Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import QSD Qas Qan Qae QG QJ Qa5 Qai QU QN QT QQ QKG Qmv Qb3d Qad QIT Qg7 Qh5 Qcb.
Import words.
Import asm.
Import QT QN QJ QbY QQ Qai Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QET Qnx Qc4 Qa5 QaM Qak.
Import Qad Qae QN QT QU QQ QG QJ QaX QPM QaP Qab QvP Qh5 QcGX Qs9 Qmv.
Import Qak Qnx Qcb Qc4 Qai.
Import Qb3d QoN QQG QbY QcGk QcGm QcGl QXX Qb3r QcGn QIT QcGt QcFW QcH1 QcH2.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->YQi start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbO sc msg 152/\YbO sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhnp input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcH4.
Module QuY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb8 QaiF QQ Qah QJ QN QT Qab Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QeP Qb2M Qb2R Qb2Q Qgw QgC Qcb QXX.
Definition Yhnv {F}(first:state 64 F)bs pl rows n bo arr ws:=exists rcs count logs logdata stable data,YpS first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\ YVT first(w2n data+128) /\w2n bo+88<=w2n rcs/\ w2n rcs+w2n count*16+16<=w2n logs/\w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n arr/\ w2n arr+128<=w2n stable/\w2n stable+24<=w2n data/\ YeR first logs logdata 0 16/\YeR first stable data 0 16/\ Yeiq first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem Yhnw input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->Yj first=Yj b ->YbR first bo arr pl rows n bs ws ->Yhnv first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yeig input ctxt s0 k sys lower D Sys Cut U P)as(b' &out&rcs&req&count&logs&logdata&stable&data&At' &_&Space&Size&Head&End&Stable&Data&Fields&Installed&Lw&Sw).
assert(b'=b)by(exact(YeT start b' b(proj1 M)At' At));subst b'.
assert(F:YpS first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(YpS(Yj first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YVT first(w2n data+128)).
{ change(YVT(Yj first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:YeR first logs logdata 0 16).
{ change(YeR(Yj first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:YeR first stable data 0 16).
{ change(YeR(Yj first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(Yeiu input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)as(pub&rr&cnt&_&_&_&Bs&_&_&Miss).
destruct(proj1(proj2(proj2 F)))as(hp&H&Fit&Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(Yeis first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End QuY.
Module QVe.
Import Base.
Import panSem.
Import QZ QPu Qab QLj.
Lemma Yhnx {F}(s t:state 64 F)bs tx msg fence first:Yj t=Yj s ->YOX s bs tx msg fence first ->YOX t bs tx msg fence first.
Proof.
intros Frame(sender&regions&Cell&Query&Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yl z msg 16)Frame)Cell).
- exact(conj Query(Ywg s t bs tx msg fence first regions Frame Tables)).
Qed.
End QVe.
Module QU2.
Import Base Classical.
Import words.
Import panSem.
Import Qby Qof QZ Qaa.
Open Scope N_scope.
Definition YT5(msg te a:word 64):=a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.
Lemma Yhny {F}(s t:state 64 F)msg te:YhR s msg te -> (forall a,YT5 msg te a ->memory t a=memory s a) ->YhR t msg te.
Proof.
intros(Cap&Gap&Link&Zero)Keep;split;[exact Cap|split;[exact Gap|split]];unfold Yl in*;rewrite Keep;auto;unfold YT5;auto.
Qed.
Lemma Yhnz {F}(site route:state 64 F)ls msg te packet stop: (Yl site msg 24=Word(n2w 0) ->YhR site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->YhR route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yl in Zero;rewrite Older in Zero by(rewrite Yq by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_&Gap&_).
apply(Yhny site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yq by lia;lia.
Qed.
Lemma Yho0 {F}(s:state 64 F)msg te a:YhR s msg te ->YT5 msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros(Cap&Gap&_) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition Yho1 {F}(s:state 64 F)msg te:=YhR s msg te/\Yl s msg 104=Word(n2w 0).
Lemma Yho2 {F}(s t:state 64 F)msg te:Yho1 s msg te -> (forall a,YT5 msg te a ->memory t a=memory s a) ->Yho1 t msg te.
Proof.
intros(E&Code)Keep;split;[exact(Yhny s t msg te E Keep)|].
unfold Yl;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QU2.
Module QQp.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qmv QJS Qdw QcC Qat QbV Qae QZ Qaa Qek Qau Qby QaR QkM Qb3 QU.
Open Scope N_scope.
Definition Yho3 {F}(s:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Yl s msg 32=Word key/\ Y7 s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Ycg 20(fun b len=>owns b len \/extra b len)key.
Theorem Yho4 {F}(s t:state 64 F)bs tx msg fence first packet stop owns:88<=w2n msg ->Yej7 s bs tx fence ->Yejt s msg msg ->YaV s bs tx msg fence first owns ->table_heap_frame s t packet stop ->w2n packet+24<=w2n stop ->Yho3 t bs tx msg fence first(Yai owns packet stop).
Proof.
intros Low(cold&added&Cb&Ct&Cready) (_&key&lo&hi&hp&warm&Cell&H&_&_&Lo&Size&End&Query&Cw&Separated)Tables Frame Growth.
destruct Tables as(h&os&fs&ws&P&Al&Max&Bl&Tx&Fence&After&Bound&Bs&Ts&B&T&W&Group&ND&Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
assert(Cold:os=cold).
{ apply(Yv9 s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(Yv9 s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(Yv9 s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo/\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaV s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Ydw s fence r d size(Cready r C)Seg);unfold YU;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as<-.
pose proof(Ycyh s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yai owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+apply(Yen t bs tx msg fence first(Yai wide hp stop)final);[unfold final,Yai,wide;tauto|now apply Yzj].
+destruct Query as(Fit&Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)].
Qed.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QHu Qb4X QlD QJ QT QN Qbt Qzh.
Definition Y45 {F}(s:state 64 F)bs tx msg fence first owns:=Yepv s bs tx msg fence first owns/\ forall key,Ya s(strlit "addr")key ->Yl s msg 32=Word key.
Lemma Yho5 {F}(s:state 64 F)bs tx msg fence first owns ls rt:code s=Yi ->Ya s(strlit "msg")msg ->Yho3 s bs tx msg fence first owns ->QJ.entry_call s(strlit "account_deployable")YFz(Yh guestFn_account_deployable)ls rt ->Y45(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key&extra&Cell&Rows&Query)(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(w& -> &Local&_).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read; [injection Args as ->|discriminate Args].
destruct(YKx s(strlit "msg")32 w Read)as(ptr&Named&Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as<-;rewrite Cell in Value;injection Value as<-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as<-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h&os&fs&ws&Hp&Al&Max&_).
exact(YHm s(set_locals ls(dec_clock s))bs tx msg fence first h h _ Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.
Theorem Yho6 {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:code route=Yi ->owns bs 80 ->Yej7 site bs tx fence ->YaV site bs tx msg fence first owns ->Yl site msg 24=Word ptr ->(ptr=n2w 0 ->Yejt site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->forall loc rt,QJ.entry_call route(strlit "account_deployable")YFz(Yh guestFn_account_deployable)loc rt ->Y45(set_locals loc(dec_clock route))bs tx msg fence first(Yai owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yl in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yq by(pose proof(w2n_lt packet);lia);lia).
unfold Yl in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h&os&fs&ws&_&_&_&Bl&Tx&Mt&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bs 80 Bs).
exact(Yho5 route bs tx msg fence first _ loc rt C Named(Yho4 site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.
Import QGI.
Import Qab Qaj.
Lemma Yho7 {F}(s t:state 64 F)bs tx msg fence first owns:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yho3 s bs tx msg fence first owns ->Yho3 t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key&extra&Field&Gr&Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h&os&fs&ws&H&A&Max&_).
exists key,extra;split;[unfold Yl;rewrite Mem;exact Field|split;[|exact Query]].
refine(YHm s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yn;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition Yho8 {F}(s:state 64 F)bs tx msg fence first owns:=YwZ s tx fence/\Yho3 s bs tx msg fence first owns.
Lemma Yho9 {F}(s t:state 64 F)bs tx msg fence first owns:Yj t=Yj s ->Yho8 s bs tx msg fence first owns ->Yho8 t bs tx msg fence first owns.
Proof.
intros E(S&K);split;[change(YwZ(Yj t)tx fence);now rewrite E|].
exact(Yho7 s t bs tx msg fence first owns(f_equal(@Yx F)E) (f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.
Import QU2 Qof.
Lemma YhoA {F}(site route:state 64 F)ls ptr msg te packet stop:Yl site msg 24=Word ptr ->(ptr=n2w 0 ->Yejt site msg msg) -> (Yl site msg 24=Word(n2w 0) ->YhR site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->Yho1 route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(Yhnz site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yl route msg i=Yl site msg i).
{ intros i Bound;unfold Yl;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QQp.
Module QTx.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qmv QZ Qaa Qby.
Open Scope N_scope.
Definition Yy2 {F}(s:state 64 F)msg:=forall key,Yl s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key.
Lemma YKr {F}(s t:state 64 F)msg:Yl t msg 32=Yl s msg 32 ->Yy2 s msg ->Yy2 t msg.
Proof. intros Eq Before key At;apply Before;now rewrite<-Eq. Qed.
Lemma YhoB {F}(site route:state 64 F)ls ptr msg packet stop:Yl site msg 24=Word ptr ->(ptr=n2w 0 ->Yejt site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yl route msg 24=Word(n2w 0) ->Yy2 route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yl route msg i=Yl site msg i).
{ intros i Bound;unfold Yl;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_&k&lo&hi&hp&warm&Cell&H&Al&Floor&_).
apply(YKr site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as<-;auto.
Qed.
End QTx.
Module QcH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbRY QcZ QJ QbK Qab Qbo QaG QQ QT QU Qac.
Open Scope N_scope.
Definition YhoC:exp 64:=Var Local(strlit "child").
Definition YhoD:=match Yjy with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition YhoE:=Yvl(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yjy=Seq(If YhoD(Dec(strlit "parent")One(Var Global(strlit "ev")) (Seq(set_ev YhoC) (Dec(strlit "err")One(Const(n2w 0)) (Seq YFA(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return YhoC))))))panLang.Skip) (Seq YhoE(panLang.Return YhoC)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yjy YFA.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YhoF(before after:state 64 F->Prop)(p:prog 64):=forall s r t,reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaX r ->after t.
Lemma scoped_seq A B C p q:YhoF A B p ->(forall s,B s ->C s) ->YhoF B C q ->YhoF A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as<- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q: (forall s v,A s ->eval s e=Some v ->B(set_var k v s)) -> (forall s t,Yj t=Yj s ->C s ->C t) ->YhoF B C q ->YhoF A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as<- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma YhoG A B g p q:YhoF A B p ->YhoF A B q ->YhoF A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E; [exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YhoH(A B:state 64 F->Prop)e: (forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->YhoF A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Apply s v At Live V)|contradiction].
Qed.
Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s/\Ya s(strlit "child")frame/\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s/\YF s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s/\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YFA s ->active s ->Ya s(strlit "msg")message ->evaluate(YFA,s)=(r,t) ->YaX r ->active t.
Hypothesis restore:Yez root start P YhoE.
Lemma return_child_keeps_P:Yez root start P(panLang.Return YhoC).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _<-;match goal with|-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem YhoI:YhoF named P Yjy.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply YhoG.
- apply(scoped_decl named named P);[|exact same|].
+intros s v(Ps&Name&Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in*;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
*apply YhoH;intros s v At(Ps&Name&Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as<-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YF;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps&Ev) &Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A&Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply YhoH;intros s v At(Ps&_)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps&_)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact Ps.
Qed.
End Scope.
End QcH5.
Module QcH6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ Qd7 QfF Qdx Qaj Qab Qbf QQ QG Qac QJ Qap Qby QN QT QU Qak QbX QaH Q3u QxM Qkm QlD Qmv QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhoJ:=Seq(Yvl(strlit "mark_account_created")[Var Local(strlit "target")]) (Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Local Abbreviation clear:= (Yvl(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhoJ)).
Lemma YhoK {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.
Lemma YhoL {F} mark target(u s:state 64 F)key sh e b:mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.
Theorem YhoM {F}(en site:state 64 F)msg tx fence:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->caller_path(Ypy(strlit "process_message"))YfG site creation_body en ->exists z,reached creation_body en YhoJ z/\ caller_path(Ypy(strlit "process_message"))YfG site YhoJ z/\ Yx z=Yx en/\memaddrs z=memaddrs en/\be z=be en/\ forall key,Yl en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=Ypy(strlit "process_message"))in*.
destruct(YhoK mk YfG site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(Yb3 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk YfG site(Seq clear YhoJ)(set_var(strlit "target")v d)).
{ exact(YhoL _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfI v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhoJ)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qmv.Yxr _ _ mk YfG site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y8p caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YFx en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YSH(set_locals env(dec_clock caller))fin v Md(YenI _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YKx d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yl mid msg 32=Word w)in ReadCell;unfold Yl in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yl en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcH6.
Module QcH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QGI Qb4Z Qb3o Q5u QcG QaR QkM QkS QaD Qau Qa0 QaT Qat QbE QaA QeO QaB Qb4X QT QQ Qab Qas Qb3 QZ Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YhoN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yepv s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) -> (YwZ s tx fence ->YwZ t tx fence) /\reg t/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yep 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(Yep 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Yqg in Tail;subst t.
destruct(Ymj s mid 56 "addr" tx(Yo stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 56=Word(Yo stored)).
{ change(Yl(Yj en)tx 56=Word(Yo stored));rewrite Entry;exact(proj2 Slot). }
destruct(Yepm false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec(Yo stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr&Catalog) &Words).
split.
{ intro Old.
assert(Seed:YwZ en tx fence).
{ change(YwZ(Yj en)tx fence);now rewrite Entry. }
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yl fin tx off=Yl en tx off).
{ intros off Hi;unfold Yl;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0&os&fs&ws0&_&_&_&_&Fit&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
change(YwZ(Yj mid)tx fence);rewrite Exit;split.
- exact(Yeq0 en fin bs tx msg fence first wide false spec(Yo stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
- exact(YenQ en fin bs tx msg fence first wide false spec(Yo stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(YgR fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(Yen fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcH7.
Module QcH8.
Import QZ Qmv.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcH6 QxM QbRY QcH5 QFu QaM Qji QcZ Qd7 QBz QfF QaWh QdR QUz Qdx QbK Qaj Qab QQ QG Qac QJ Qaf Qaq Qbo QGV QaV Qap QbP Qae Qad Qby QN QT QU Qak QbX QaH.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Ypy(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjy).
Proof. reflexivity. Qed.
Lemma YhoO {F}(s:state 64 F)p ls rt msg:code s=Yi ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses(M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:YiN entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YJ q(strlit "state_restore")args ->YcR root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YJ q(strlit "create_finish")args ->reached root entry q s ->P s ->QaG.YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Hypothesis placed:forall s t fr,reached root entry Ycq s ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr.
Local Opaque evaluate Yi Yjy YFA.
Lemma YhoP args:Yez root entry P(Yvl(strlit "state_restore")args).
Proof.
refine(Y3E root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[Yvl Yfm local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Theorem YhoQ msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall s t,mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry ->(forall key,Yl entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t/\Q t) -> (forall s t,reached root entry(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->evaluate(Yvl(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) -> (forall s ls rt fr mid,caller_path(Ypy(strlit "process_message"))YfG s root entry ->reached root entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->evaluate(Ycq,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(Yhh _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(YhoM entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr root entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm&Key).
destruct(Qmv.Yxr root entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(Ykq _ _ _ _ _ Path _ _ Eval)as(u&U&Close);rewrite Run in U;injection U as<-.
destruct(YTq _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y2h _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YFA x ->P x/\QaG.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YFA,x)=(r,out) ->YaX r ->P out/\QaG.YF out fr).
{ apply Yg79;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> &Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(YhoO u p ls0 rt0 msg(YN _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhoI root entry P fr msg M same ev_write Catch(YhoP[Var Local(strlit "snapshot")])en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End QcH8.
Module QcH9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcG Qby Qae QQ.
Open Scope N_scope.
  Theorem YhoR {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbK(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(YhJ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End QcH9.
Module QcHA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRY QU QcH8 QcG QkS QzZ QQ QJ Qab Qac QcK Qby QT Qap QGI QbFB.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhoS f:=forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YwZ en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->reg z/\forall a,watch a ->memory z a=memory en a.
Definition YhoT:=forall en z v,reached body entry(Yh guestFn_get_account)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YwZ en tx fence ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->YwZ z tx fence/\ reg z/\forall a,watch a ->memory z a=memory en a.
Definition YhoU(Q:state 64 F->Prop):=let f:=Yh guestFn_modify_state_commit in forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YwZ en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->Q z/\reg z/\forall a,watch a ->memory z a=memory en a.
Theorem YhoV(Q:state 64 F->Prop): (forall s t,Yj t=Yj s ->Q s ->Q t) ->mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->YwZ entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoT ->YhoU Q ->Q last/\reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YfVy entry last ret(fun s=>YwZ s tx fence/\P s) (fun s=>Q s/\P s)M(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(YwZ(Yj t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0&Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C&R&W)Ev;destruct(Read en z v At Arg R C Ev)as(C0&Final&Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(YenU pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YhJ pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C&R&W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend&Final&Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.
End Nonce.
End QcHA.
Module QcHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcG QkM QkS QaT Qat QT QN QQ Qab QU Qas QZ QGI QQp Qkm QbRY QcH7 Qbt QJ.
Import extra.
Import QcHA QJ Qek.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Definition YhoW {F}(s:state 64 F)bs tx msg fence first owns:= (exists key,Ya s(strlit "target")key/\Yl s msg 32=Word key) /\ Yho3 s bs tx msg fence first owns/\YwZ s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition YhoX:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcZ.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Ycg 20 wide key ->reg en wide ->YwZ en tx fence ->YhoT en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ YhoS en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yh guestFn_modify_state_commit).
Definition YhoY(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcZ.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Ycg 20 wide key ->reg en wide ->YwZ en tx fence ->YhoT en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ YhoU en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem YhoZ(s t:state 64 F)(Q:state 64 F->Prop): (forall u v,Yj v=Yj u ->Q u ->Q v) ->let call:=Yvl(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcZ.creation_body entry call s ->lower<=clock t ->YhoW s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoY Q ->evaluate(call,s)=(None,t) ->Q t/\reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcZ.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read&Commit).
destruct(YhoV en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend&Final&Keep).
pose proof(YgR fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(Yen _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.
Theorem Yhoa(s t:state 64 F):let call:=Yvl(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcZ.creation_body entry call s ->lower<=clock t ->YhoW s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoX ->evaluate(call,s)=(None,t) ->reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(YhoZ s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QcHB.
Module QcHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQr QbRT QbRa QbRb QcHB QbRY QZ QU QxM QcH8 QcG QkS QbP QzZ QQ QG QcZ Qae QJ Qaj Qab Qac QY QaU Qaq QcK QcH9 Qby QaV QT Qap Qad.
Open Scope N_scope.
Import Qb9J.
Local Example finish_body:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaM Qd7 QaH.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhob:=forall s ls rt child z,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->reached creation_body entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhoc:=forall q args s child ls rt r z,reached creation_body entry q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yah r ->lower<=clock z ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhod:=Yhob/\Yhoc.
Definition Yhoe(call:state 64 F)ptr:=exists finish install last val,reached creation_body entry(Yh guestFn_create_finish)finish/\ reached(Yh guestFn_create_finish)finish YEq install/\ evaluate(YEq,install)=(Some(panSem.Return val),last) /\ reached YEq install(Yh guestFn_set_code)call/\ Yn install ptr/\Yf2A install call ptr/\Ya install(strlit "msg")msg/\ w2n msg+176<=w2n ptr/\forall a,watch a ->memory install a=memory entry a.
Definition Yhof:=Yhod/\ (forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->Yhoe site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site ->reg fin/\forall a,watch a ->memory fin a=memory site a).
Theorem Yhog last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YiN entry(strlit "evm_empty") -> (forall s t fr,reached creation_body entry QaH.Ycq s ->evaluate(QaH.Ycq,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry -> (forall key,Yl entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->YhoW t bs tx msg fence first owns/\reg t/\forall a,watch a ->memory t a=memory s a) ->YhoX entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->Yhof ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process&Restore) &Install)Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E(R&W);split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(YhoQ entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>YhoW s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R&W);split;[exact(YhoR s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R&W)Enter E Flow.
pose proof(Ybz creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia) (YgR s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt&Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YF6 _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(Ybz creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg7D P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yg6t site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaP _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia)Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj _(proj2 ExecInit))))))))).
- unfold Ya;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg7I P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs&Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key&Rt&Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs&Old)Eval;pose proof(YaP _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhoa entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt&Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(Ybz creation_body entry YfG s(strlit "process_message") [Var Local(strlit "msg")]Ycq ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia) (YgR s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QcHC.
Module QcHD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->YwZ en tx fence ->YwZ mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>YwZ s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(YenS s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(Yeq2 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
refine(YenS x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=Yh guestFn_account_deployable in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepf en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->registered en ->YwZ en tx fence ->YwZ mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcHD.
Module QcHE.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI QcHD Qek Qby.
Import panLang.
Import Qf5 Q2H Qdx Qb4B.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example nonce_getter_checked:Yfm YmL(phrase_tree_check YWC Yepb 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->reg en ->YwZ en tx fence ->YwZ mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcHE.
Module QcHF.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qf5 Q2H Qdx Qb4B.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx Q9K.
Local Example pre_getter_checked:Yfm YmL(phrase_tree_check YWC Yepb 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Yepw body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem Yhoh body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.
Theorem Yhoi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof. apply(Yhoh getter(or_introl eq_refl)). Qed.
End QcHF.
Module QcHG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcG QQ Qae QJ Qab Qby QT Qad.
Open Scope N_scope.
Import QbAw Qb43 Qb3 Qb5.
Import alignment.
Theorem Yhoj {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:let reg:=fun st extra=>YbK st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t top ->aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->reg t(Yai owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark&old&fresh&warm&Ptr&A&Max&_).
unfold Yn in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as<-.
  set(u:=set_memory(fun a=>if w2n a<? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yeog false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a<? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y4d u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+intros b len[B|[-> ->]];[now left|right;lia].
+intros a End;change(memory t a=(if w2n a<? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yeog false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al ltac:(lia)L F0 Ix Names Dom Byte Mem)).
Qed.
End QcHG.
Module QcHH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRb QcHB QbRY QU QcH8 QcG QkS QzZ QQ QG QcZ Qae QJ Qab Qac QY QaU QcK Qby QT Qap Qad.
Open Scope N_scope.
Import Qmv QcHC QcHG Q67 QJl Q2c Qan QkM Qb3.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(YbK s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yhok:=Yhod entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch/\ forall call site fin hp ptr len value,reached creation_body entry(Yh guestFn_set_code)call ->Yhoe entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiK site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(YiK,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yai owns hp top) ->reg fin(Yai owns hp top) /\forall a,watch a ->memory fin a=memory site a.
Theorem Yhol start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 -> (forall a,watch a ->w2n YG<=w2n a/\w2n a+8<=w2n packet) ->Yhok ->Yhof entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other&Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfrf call fin hp len _ _ _ value Mc Ptr Max Len(Y6j start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yac hp(n2w 32))in*.
assert(Group:reg site(Yai owns hp top)).
{ refine(Yhoj call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(YmB _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group)as((Gr&Cat) &Keep).
split.
- refine(YgR last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yen last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End QcHH.
Module QcHI.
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
Import Qas Qat QfS Qae QaT Qa9 QT QJ QaQ QiN QdO QcG Q2G Qab QJX QJs QxM.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YSC s tx hp.
Import QbM1.
End QcHI.
Module QZ9.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0u Qfc Qbf Qaj QT Qaf Qac QQ QN QJ Qab.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Local Abbreviation make_key:= (Yh guestFn_sk_make).
Local Abbreviation del:= (Yh guestFn_jdel).
Local Opaque evaluate Yi guestAst arithmetic_reader Yh.
Theorem Yhom {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) -> (forall s z,Yj z=Yj s ->P s ->P z) -> (forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) -> (forall b u v value,(b=mark \/b=make_key \/b=del) ->reached destroy en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control&Mark&Make&Delete).
assert(Calls:Yyp destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yj v)eq_refl).
pose proof(Lift(Yj u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
exact(Same u v(path_mapped _ _ _ _ M Visit) (@Yb3 F 10 f Pure vs body ls sh Lookup u v _(YN _ _(proj1 M)_ _ Visit)Eval)D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step mark u v value(or_introl eq_refl)Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step make_key u v value(or_intror(or_introl eq_refl))Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step del u v value(or_intror(or_intror eq_refl))Visit Eval Iu). }
apply(Lift(Yj t)t eq_refl).
exact(YNH destroy en P(proj1 M)(fun _=>false)destroy_callee Calls ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl Start)).
Qed.
End QZ9.
Module QcHJ.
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
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qbi Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qdq QaD.
Import QsX Qpl QaJ QgR Qhl ProtectedGlobal.
Import Qas QTb QaR Qb8s Qb8t Qb8u QJw Qm5 Qsd.
Local Opaque Yi evaluate.
Import Qk3 QoW.
Theorem Yhon {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->YnC s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybl s hp r ->YEv s r) ->Y7 t bs tx msg fence first owns/\YnC t bs pl rows n bo arr tx log buf cell dir floor packet bytes/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(Yf0q s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&Gap).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yxk s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yxk s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybv s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yo r))by(congruence).
destruct(Yf0s s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(YeDm _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd4j s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXm s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydn t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd3i s t hp reg(old++pre)r post Group Unique Dom Byte(Ywu s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact GroupT|split].
*exact(Yf0r s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
*exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End QcHJ.
Module QcHK.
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
Import Qas Qat QbO Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QT QJ QZ QaQ Qb5 QaE QiN QdO Qac Qab QkS Qb4a QJs Qb3.
Import Qdv QbM2 Qb9A QcHJ Qb0k QcG Qby QkM.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhoo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbC s log ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->Yf1i s dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->evaluate(del,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len B;apply Base;now left).
assert(Tables:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(Yen s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(YebR del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yy8 s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YP)by(apply Cover;left;left;unfold YbE;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(Yeq4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(YfrE s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(Yhon en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(YgR last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End QcHK.
Module Q4S.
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
Import Qat QbV Qa0 QeX Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf QWs QcG.
Theorem Yhop {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YD b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcP parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YDN s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydw s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q4S.
Module QZ2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0t QbMj QcT QT QU QQ QN QJ Qb3 Qau Qac Q5u Qio Qaz QaD QcG Qas QaT Qa0 QcH Qa9 QaQ.
Open Scope N_scope.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Lemma reached_mark_key {F}(en s:state 64 F)key:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb0t.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygm ProofBatch0074.Qb0t.Yebn(fun _=>false)ProofBatch0074.Qb0t.is_set Decl Parents destroy en s mark M Root Off At Mark)as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YftK en u p args key ls rt M Buf Fit Path Called Entry).
Qed.
Theorem Yhoq {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let key:=YE bs in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->(forall b len,base b len ->owns b len) ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->reg t/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qio.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y2V en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(Yepm false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YD;rewrite(YoW key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QZ2.
Module QcHL.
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
Import Qas Qat Qa0 Qau QfS Qae QaD QaT Qa9 QQ QT QJ QZ QaQ QaE QiN QdO QbE QcG Qac Qab QkS QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbM3 Qb9A QPC Qdv QaU.
Open Scope N_scope.
Import QZ9 QcHK Q4S QZ2 Qio QfK QUm Qeu Qbe.
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhor {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YE bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->YbC en log ->YbW bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 -> (forall u v value tab,reached clear_storage en del u ->Yl u tx 32=Word tab ->reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf1i u tab) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J&Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qio.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len/\YD b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YD;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s/\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(Yhom en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhoq en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjU u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*exact(Yhop u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
*intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+destruct(YZP en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yl u tx 32=Word tab)by(unfold Yl;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yhoo u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcHL.
Module QcHM.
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
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG QGI Qac Qab Qb4Z QkS QJX QJs Qek Qb3.
Import panLang.
Import Q7P Qfc QFq Qby.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbM3 Qb9A QPC QaU.
Open Scope N_scope.
Import QcHJ Qb9B QkM QayI Qab8 Qef Qmv.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Example undo_control:checked_frame_control Yd4I YeL7 undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi guestAst Yh.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64) (owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhos(body:prog 64)(u:state 64 F):=exists spec tab,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\ Yl u tx(record_offset spec)=Word tab/\Ya u(strlit "t")tab/\Yf1i u tab/\ (body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key/\Ya u(strlit "value")value/\ (forall b len,owns b len ->wide b len) /\Y7 u bs tx msg fence first wide/\Ycg(record_key_size spec)wide key).
Definition Yhot:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->Yhos body u \/ (reg v/\forall a,watch a ->memory v a=memory u a).
Theorem Yhou t ret:mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Yhot ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(R&W);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:Yyp undo en P YeL7).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YeL7 in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yh guestFn_htab_set);auto.
- lookup_merge_table_body L(Yh guestFn_htab_del);auto. }
destruct(Lift(Yj u)u eq_refl Iu)as(R&W).
apply(Lift v(Yj v)eq_refl).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv&Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec&tab&S&Mut&Slot&Tab&Links&Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key&value&wide&K&V&Inc&Group&Fit&Words).
destruct(Yf1l false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)as(_& (Gw&C) &Cells).
split;[exact(conj(Yen v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(Yhon u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G&C&Cells).
+intros _ h row H((_&Field) &_)Ready;exact(Links _ row H ltac:(congruence)Ready).
+split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,Yd4I p=true ->YHg undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yj u)u eq_refl Iu)as(R&W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as<- <-;try exact Iu.
apply(Lift _(Yj _)eq_refl);split;[|exact W].
eapply YhJ with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yj t)t eq_refl).
exact(YNH undo en P(proj1 M)Yd4I YeL7 Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcHM.
Module QcHN.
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
Import QbRa QbRb QcHB QbRY QZ QU QcH8 QcG QkS QzZ QQ QG QcZ Qae QJ Qab Qac QY QaU Qaq QcK Qby QaV QT QN Qap Qad.
Open Scope N_scope.
Import Qmv QcHC QJl QkM Qb3.
Import alignment.
Import Q1Z QaT QcHH QbMK Qa0 Qb9A QbM3 Qas Qdv QaE Qek QaD Qau Qac QcHL Qaz Qcd QcHM Qadn QdF QKg Qak.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbK s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y9E:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition Yhov:=forall q args s ls rt rv z,reached creation_body entry q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->Yhot call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem Yhow:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n/\YD b n a) ->Yhov ->forall q args s body ls rt r z,reached creation_body entry q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns ->reg z owns/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCx call z rv Eq Ev)as ->.
exact(conj(YgR call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(Yhou call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.
Definition Yhox(process:Prop):= (process/\Yhov) /\ forall call site hash ptr len,reached creation_body entry(Yh guestFn_set_code)call ->Yhoe entry msg watch call ptr ->reached(Yh guestFn_set_code)call YiK site ->Yn call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hash(n2w 32)in let wide:=Yai owns hash top in w2n hash+32<=w2n top ->Yn site top -> (forall x fin v tab desc,reached YiK site(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->reg x wide ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yf1i x tab) /\ (forall x fin v key,reached YiK site(Yh guestFn_modify_state_commit)x ->Ya x(strlit "addr")key ->Ycg 20 wide key ->reg x wide ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin -> (forall u z value tab,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_jset)u ->Yl u tx 16=Word tab ->reg u wide ->evaluate(Yh guestFn_jset,u)=(Some(panSem.Return value),z) ->lower<=clock z ->Yf1i u tab) /\ (forall u z value,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_destroy_storage)u ->reg u wide ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->lower<=clock z ->forall d last rv tab,reached(Yh guestFn_destroy_storage)u(Yh guestFn_jdel)d ->Yl d tx 32=Word tab ->reg d wide ->evaluate(Yh guestFn_jdel,d)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf1i d tab)).
Definition Yhoy:=Yhox(Yhob entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yhoz:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbC entry log ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall a,watch a ->exists b n,owns b n/\YD b n a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->reached creation_body entry(Yh guestFn_get_account)x ->Ya x(strlit "addr")key ->Ycg 20 extra key ->reg x extra ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg fin extra/\forall a,watch a ->memory fin a=memory x a) -> (forall u,reached creation_body entry(Yh guestFn_destroy_storage)u ->installed_key_address u) ->w2n(YE bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->watch(msg+n2w 32)%w ->(exists key,Yl entry msg 32=Word key/\Ycg 20 owns key) ->Yhoy ->Yhok entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key&AtEntry&OwnedKey) ((Process&Replay) &Writers);split.
{ split;[exact Process|].
exact(Yhow M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yai owns hash top).
set(P:=fun x:state 64 F=>reg x wide/\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong&Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yl in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address. }
assert(Query:Ycg 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yfrb site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yf1i x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Ycg 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y1X hash top hash 32 Al(YmB _ _) (N.le_refl _)Fit a W). }
pose proof(Yl8 creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(YfrF x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y9E tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y9E;cbn[List.In];tauto)ltac:(unfold Y9E;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt&Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b&n&O&Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R&Prev)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide/\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln&Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(Yl8 creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(YhiT x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW).
+intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yl8 creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(Yhor u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Writers.
End QcHN.
Module QcHO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcHB QcG QZ QxM QQ QcZ Qd7 QaM QJ Qaj Qab Qac Qby QU Qae QbRY QT QcH6 Qmv Qb3w.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yhp0(s:state 64 F)(Q:state 64 F->Prop):mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall x y,Yj y=Yj x ->Q x ->Q y) -> (forall(u z:state 64 F),mapped u ->Yx u=Yx entry ->memaddrs u=memaddrs entry ->be u=be entry -> (forall key,Yl entry msg 32=Word key ->Ya u(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->reg u ->YhoW z bs tx msg fence first owns/\reg z) ->YhoY entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(YhoM entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ _ z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key&Reg).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(YhoZ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma Yhp1(Q:state 64 F->Prop):YhoY entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->YhoX entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End QcHO.
Module QcHP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxM QGI Q2G QcG QaR QkM QkS QaD Qau QaT Qat Qb4X QT QN QQ Qab QU Qas Qb3 QZ Qaa QQp Qkm QbRY QcH7 Qbt Qzh QJ Qaj.
Import extra.
Open Scope N_scope.
Theorem Yhp2 {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yho3 en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) -> (YwZ en tx fence ->YwZ t tx fence) /\ (exists key,Ya t(strlit "target")key/\Yl t msg 32=Word key) /\Yho3 t bs tx msg fence first owns/\reg t/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(Yho7 en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yl in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YHm s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Yepv call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yen call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(YhoN call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account&Final&Keep).
set(out:=set_locals(locals s)fin).
pose proof(YgR fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
pose proof Group as(h&os&fs&ws0&Ptr&_&_&_&_&Fm&Mf&_).
assert(FinalCell:Yl out msg 32=Word key).
{ unfold Yl;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(YwZ fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(YwZ s tx fence);destruct Old as(Storage&Row);split.
- apply(YFx en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YYF en s tx fence Row Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(Yen out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End QcHP.
Module QcHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap QbQ Qgk QaG QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QeG Qcs Qjc QcG QkS Qby Q6P Qb6g Qb6d Qb4z QtD.
Theorem Yhp3 {F}(s t:state 64 F)rv k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->YCI s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YA driver s=Some k ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->k<=99+Yew9/\YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory x a=memory s a).
change(k<=99+Yew9/\P t).
apply(YewH s t rv k P M Ready Run Work).
- intros x y E(Rx&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx&W).
destruct(Yerb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry&Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yvn en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
destruct(Yert en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz&Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QcHQ.
Module QcHR.
Import QN Qak QZ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qc7 Qai QdZ Qan QaR QY Qaq QU Qad.
Import panProps.
Import Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qf5 Q2H Qdx Qb4B.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx Qdg QcHF Qb4X Q9K Qav Ql1 QaV Q1W QaT Qat QbE Qa0 Qbm QhA Qdt QcK Q7q QbJ0 QcS QbLB.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaD root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yhp4 {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:YYH root ->mapped en ->reached root en site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in Y7 call bs tx msg fence first owns ->scratchStart<=w2n a ->evaluate(body,call)=(r,z) ->Yah r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&Bs&Ts&Bl&Tx&W&Group&_)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ybz root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yepu root en call Source(proj1 M)Inside)as(field&holder&dst&key&Choice&Fields).
refine(Yd64 call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&_).
- rewrite Ts in G;injection G as<-.
destruct(Ybv call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&it&post&Eq& (_&Field) &_).
change(Yl call tx 8=Word(Yo it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as<-.
destruct(Ybv call bs _ old YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre&it&post&Eq& (_&Field) &_).
change(Yl call bs 72=Word(Yo it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.
Local Example pre_read_plan:Yfm YmL(phrase_tree_check YWC Yepb 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth pre_getter en ->YeK cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yepg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfp0 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhp4 en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(Y7s depth x cap(YN _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydyt input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaR _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcHR.
Module QcHS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbJ0 Qqa QiZ QcS QmR Qlc QnH Q2H QJ QN QT Qav Qc7 Qeh Qag Ql1.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YFp neutral getter=true/\check_live false getter=true/\YrL getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhp5 {F}(en st:state 64 F)cap:code en=Yi ->YeK cap(globals en) ->reached getter en after_block_read st ->YeK cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(YdAA getter en st cap after_block_read YWC witness_outside_arena_writers C Stable Live Safe Order At eq_refl).
Qed.
Theorem Yhp6 {F}(en st:state 64 F)cap rv:code en=Yi ->YeK cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->YeK cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(Y2Q getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition Yhp7:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))Yhp7.
Definition Yhp8:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&keeps_key key getter_member getter)Yhp8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhp9 {F}(en st:state 64 F)r key:code en=Yi ->List.In key Yhp8 ->evaluate(getter,en)=(r,st) ->FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed&Base).
exact(Yao key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QcHS.
Module QcHT.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qc7 Qai QdZ Qan QY QU Qad.
Import panProps.
Import Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qdx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx QcHF Q9K Qav Ql1 QaT Qat QhA QcK Q7q QcS QbLB.
Import Parameters.
Import QcHR QdI.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaD root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QarD.
Theorem YhpA input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall x,reached getter en after_block_read x ->YeK(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yepg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfp0 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhp4 en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydyt input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaR _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YhpB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->reached prologue parent getter en ->YeK(w2n a)(globals parent) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(YhpA input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin(reached_trans _ _ _ _ _ _ Depth Read) (fun x At=>Ydyu parent x(w2n a)(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End QcHT.
Module Q4K.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QJ Qaf Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qai QdZ Qan QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import Qek Qby.
Import panLang.
Import Qdx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx QcHF Q9K QaT Qat QhA QcK QcS.
Import Parameters.
Import QcHR QcHS QcHT QSx Qkj Qct QaG Qab Qap.
Theorem YhpC input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya9 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya9 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:YeK(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>Yhp9 en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfA2 en mid ev Stack).
+intros a Field;pose proof(proj2(YeuK ev rec a Fr Gap Field))as Above.
assert(Order:YeK(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YhpA input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yhp5 en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(Yhp6 en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q4K.
Module QcHU.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QJ Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qai QdZ Qan QY QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import Qek Qby.
Import panLang.
Import Qdx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx QcHF Q9K Qau QaT Qat QhA QcK.
Import Parameters.
Import QcHR QcHS QcHT Qab Qap.
Import Q4K RegisteredStackPhrase.
Theorem YhpD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->forall en mid val key ev rec origin,reached root site getter en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Ycg 20 owns key ->let observed:=Yerv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R&St&W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(Yhoi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1&W1).
pose proof(YhpC input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QcHU.
Module QcHV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QS8 Qxf QbP QJ QQ FrameIterationWork QaH Qap QZ.
Import QaG Qab QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhpE input ctxt s0 k s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->YF s child ->Yl s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(Ye8 input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof(Ye8 input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(YbVe op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)as(fp&sp&fr&rec&base&_&_&_&Named&_&_&_&_&_&_&Height&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as<-;change(Yl(Yj s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QcHV.
Module RegisteredDispatchFrame.
Import QaV Qbc Qxi Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb4 QcG Q6P QaF FrameIterationWork Qap QQ Qct QtD Q9V Q9W QQ7 Qx8 Q97 Qad Qae Qby QY Qaq QaD QZ Qab.
Import Qb4w Qb4y QG QJ Qac QaR QkS QaJ Qb5.
Open Scope N_scope.
Import Qb4z QMy Qfx Qgu Qfa Qaa Qbo Qaj.
Import RegisteredStackPhrase Qao Qay QFX QgH QadU QdT QaF QcO QBF.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (Yerv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhpF s t op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz) &Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yert z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1&W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.
Module QcHW.
Import panLang.
Import QU QT Qgz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG Q6P QaF FrameIterationWork Qap QQ Qby QZ Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import RegisteredDispatchFrame QbTX QOf QbFu Qad6 Qbc QJ.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (Yerv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhpG s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->eval s Yar=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yl s ev 112=Word current ->Yl s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(Yjn Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=Ya2 s(n2w 71))in*.
eapply YhpF;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct Yahw as(cost&Route).
pose proof(Yd93 Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye27 en fin(n2w 71)YgEd(Yh guestFn_op_selfbalance)r observe(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgEd(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfZj _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St&_);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply Yerw;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QcHW.
Module QcHX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb4 QcG QaF FrameIterationWork Qap QQ Qby Qab.
Import Qb4w Qb4y QG QJ Qac.
Open Scope N_scope.
Theorem YhpH {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped initial ->reached QG.entry_call initial Yz a ->Yerr initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x,watch x ->w2n pl<=w2n x/\w2n x+8<=w2n packet) ->eval a Yar=Some(ValWord(n2w 74)) ->Ycs a ->evaluate(Yz,a)=(None,b) ->YbK a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbK b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ (forall x,watch x ->memory b x=memory a x) /\Ycs b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev&rec&Fr&Small&Gap&Stack)Call Reg.
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(Yers initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- refine(Yerm a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl) (path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L&Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QcHX.
Module QcHY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qgl Qb5s QYp Q9m Q6P QQ Qab Qap.
Open Scope N_scope.
Theorem YhpI {F}(s t:state 64 F)exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yetn s ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(Yyh,s)=(None,t) ->Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev&rec&Empty&Ev&Cur&Fr&Low&Gap)Err Call.
destruct(YdfG s t exn(proj1 M)Err Call)as(err&ls&u&rv&_&Arg&Body&End).
destruct(Yetw(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys&Words).
refine(Yetx Yyh s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
End QcHY.
Module QcHZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QbQ Qgk QaG QaH QJ QY Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qac FrameIterationWork Qaj.
Import Parameters.
Import QY QeG Qcs QaV Qjc QcG Qby Qae QaU QbP Q98 Q7Q Q2V QRp QcI Qka Qrv QoD QcK QPs Q6P Q9m Qac Qaq QbK Qbo.
Import QQW QbBP QbRc Q8i Q7V QCR QdF.
Import extra.
Import QbBQ Q8q.
Local Definition YhpJ f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match YB9 f with finish_other=>YhpJ f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhpK f:finish_allow f=true ->YB9 f=finish_other ->YhpJ f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match YB9 f with finish_other=>YhpJ f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhpL(root:prog 64)(start:state 64 F)lower:=forall q args s body ls rt r z,reached root start q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Definition YhpM(x call:state 64 F)parent:=exists child hp,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\Yn call hp/\ YfCV x call bs tx msg dir hp parent owns watch.
Definition YhpN(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=if bool_decide(f=strlit "set_retdata")then reg call ->exists ev,YF x ev/\YH ev/\ (args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg6q bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "state_restore")then True else if bool_decide(f=strlit "create_finish")then reg call -> (exists child,YF call child/\YH child) /\ (forall ret,r=Some(panSem.Return ret) ->Yg7J call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YKQ(memory call)child 168 264/\YKQ(memory call)child 176 272) ->reg call ->Yg7L call bs tx dir msg fence first owns watch else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->exists parent,YF call parent/\YH parent/\ (~YeuH call parent ->~YhpM x call parent ->YfCM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)else True.
Definition YhpO(en:state 64 F)lower:= (forall site f args x body ls rt r z,finish_allow f=true ->reached Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YB9 f<>finish_free ->match YB9 f with finish_other=>YhpN x call z f args lower r|_=>reg call ->YRC x f args end) /\ (forall de dv x r z,Yec9(panLang.Store de dv)=true ->reached Qcs.finish_body en(panLang.Store de dv)x ->evaluate(panLang.Store de dv,x)=(r,z) ->YaX r ->lower<=clock z ->reg x ->exists ev,YF x ev/\YH ev).
Theorem YhpP(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcs.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YhpL Qcs.finish_body en lower ->YhpO en lower ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore(Calls&Stores)Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x/\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YhJ y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx&W);destruct(S Rx)as(Ry&Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcs.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:Yez Qcs.finish_body en P Qcs.finish_body).
{ refine(YecE Qcs.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Yetx _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Yetx _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev&Ev&Fr).
destruct(Yse _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U x de k ev dst Off Ev Dst);cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YRC x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YB9 f)eqn:Kind.
- left;unfold YRC;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold YhpN in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child&Active&Placed) &Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(Yg7K(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(YhpK f Pick Kind)as Name;unfold YhpJ in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent&Active&Placed&Writes).
destruct(classic(YeuH(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcD x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yetx _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(proj1(YeuI(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(YhpM x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+destruct Live as(child&hp&Name&Gap&Ptr&Geometry).
destruct(YcD x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
pose proof(YfCU initial x site args body ls rt M0(reached_trans _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YfCW x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name Ptr Ptr Geometry Present Body)as(Post&Words&Capacity);exact(conj Post Words).
+exact(YfCI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter(YfCN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(Yetx _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(Yeu8(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
*intros AtCall;exact(Yg7M(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(Yg6s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o ev Mx Owned Room Before Active Placed(Yse _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qaru.Ye2v x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6r bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Yetx body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(Yeu1 x y f args body ls rt o Mx(Yse _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcHZ.
Module QcHa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb5s Q9m Q6P QkS QcG QaF FrameIterationWork Qbc Qao Qay QgH QJ Qab QaV Qap QQ QU.
Open Scope N_scope.
Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhpQ(s:state 64 F)(byte:word 8)lower:=let entry:=Ya2 s(w2w byte)in forall steps leaf,Ygr(w2w byte)dispatcher=Some(steps,Some leaf) ->forall res z,evaluate(leaf,entry)=(res,z) ->Yah res ->lower<=clock z ->reg entry ->reg z/\(forall a,watch a ->memory z a=memory entry a) /\ (forall exn,res=Some(Exception(strlit "EvmErr")exn) ->Yetn z).
Theorem YhpR(s t:state 64 F)(byte:word 8)lower:eval s Yar=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhpQ s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=Ya2 s(w2w byte))in*.
assert(In:List.In(N.to_nat(w2n byte))YBU)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaET in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Ygr(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yl2 _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
assert(Re:reg en)by exact(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t(w2w byte)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End&Words&_).
split;[exact(YgR z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz&Words&Layout).
destruct(Layout exn eq_refl)as(ev&rec&Empty&Ev&Cur&Fr&Low&Gap).
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(e:=set_locals ls(dec_clock caught))in*.
pose proof(Yetw e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(YgR z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(Yetx _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru&Older).
split;[exact(YgR u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcHa.
Module QcHb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgl QfD Qdz Qlx QaZ FrameIterationWork QU QaH Qm2 QT QN QeG QM9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->exists ep,evaluate(Qdz.epilogue_call,s)=(None,ep) /\ (evaluate(YoO,ep)=(None,t) \/ (eval ep Yl5=Some(ValWord(n2w 0)) /\evaluate(Ygx,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If YzP YIp panLang.Skip,s)=(None,t))in Run.
assert(On:eval s YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya5 _ _ _ _ Run)as(x&Skip&Tail);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Tail)as(ep&Epi&Choose);exists ep;split;[exact Epi|].
unfold YWR in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep Yl5)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcHb.
Module Qjx.
Import RegisteredStackPhrase QcHW Qek.
Import QcHX Qb4y QmE Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QbQ QZ Qgk QaG QaH QJ QY Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qap Qac FrameIterationWork Qaj.
Import Parameters.
Import QKF Qdz QY Qgl Qlx QfD QeG QM9 Qm2 Qcs QaV Qjc QcG QkS Qby QaU Q6P QcHY QcHZ QcHa Qb4 Qb4z QoP Qb9W Q2V QbP.
Lemma YhpS {F}(s:state 64 F):Ya s(strlit "done")(n2w 1) ->reached Ybo s Qdz.epilogue_call s.
Proof.
intros Done.
assert(On:eval s YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybo s YIp s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YzP YIp panLang.Skip)s YIp s);exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcHb.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->exists ep,evaluate(Qdz.epilogue_call,s)=(None,ep) /\ (evaluate(YoO,ep)=(None,t) \/ (eval ep Yl5=Some(ValWord(n2w 0)) /\evaluate(Ygx,ep)=(None,t))).
Proof. apply QcHb.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhpT(s:state 64 F)lower:= (forall en res z,reached Ybo s Qcs.finish_body en ->Yah res ->evaluate(Qcs.finish_body,en)=(res,z) ->lower<=clock z ->YhpO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\ (forall h last exn,reached Ybo s Yyh h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(Yyh,h)=(None,last) ->lower<=clock last ->reg h ->Yetz h).
Definition Yny(a:state 64 F):=forall ev,YF a ev ->exists current target,w2n current+40<=scratchStart/\Yl a ev 112=Word current/\ Yl a current 32=Word target/\Ycg 20 owns target.
Definition YhpU(s:state 64 F)lower:=forall en mid val key ev rec origin,reached driver s(Yh guestFn_get_account)en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Ycg 20 owns key ->let observed:=Yerv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in observed en ->observed mid.
Definition YhpV(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->reg a ->Ycs a ->YhpT a lower/\ (Ya b(strlit "go")(n2w 0) \/Ycs b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b -> ~Ye6 a op ->w2n op<>74 ->(w2n op=71 ->~Yny a) ->Yx a<>Yx s ->(forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\ (Ybw a ev 16=0 ->w2n op=71)) ->reg a ->Ycs a ->YhpQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower/\Ycs b).
Theorem YhpW(initial s t:state 64 F)rv lower:mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yerr initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall a,watch a ->w2n pl<=w2n a) ->YhpU s lower ->Yny s ->(forall ev,YF s ev ->Ybw s ev 16=0) ->Ycs s ->YhpL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->YhpV s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish&Dispatch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(YerZ s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&warm&H&Al&Max&_) &_) &_);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(Yeru x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga&Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y/\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(Yf2s a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+intros x y Same(Rx&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc&W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(YhpS a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz&Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep&Epi& [Exit|(Kind&Arm)]).
{ split;[|left;exact(YbMy ep b Exit)].
apply(Pass ep b(Yerb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ep b(YI _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child&Handler) &Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev&rec&Fr&Low&Gap&Ev&Cur&Empty&_);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(Yerd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(YhpP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial en z r lower M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (Yse _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
- intros h last exn Here Err Call TimeH Rh.
exact(YhpI h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ Ma Here)Owned Room Before(Yeu0 h(Yse _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga&Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(YhpH initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M0(reached_trans _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))Fetch Sa E(proj1 Ga))as(Rb&W&Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71/\Yny a))as[(Byte&Identified)|Missing].
{ destruct Sa as(ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YhpG a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(reached_trans _ _ _ _ _ _ At Here)Fr Gap Body ltac:(pose proof(YaP _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs) (conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb&Sb&W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(YerX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yx a<>Yx s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
destruct Sa as(ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybw,Yl;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yl in*;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf&Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(YhpR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qjx.
Module QcHc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QQ QN QT Qap.
Open Scope N_scope.
Import QcG Qaj QbN4 Qab QaU QcK QJ Qaf Qf2 QdF Qak Qac Qae Qad.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpX:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeU(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YhpY {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg u ->Q u ->reg v/\Q v/\forall a,watch a ->memory v a=memory u a) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\Q t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x/\Q x/\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y/\P y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& ((Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru&Qu&Words)Frame High Names Ix;split;[exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg&Q0&W).
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia)Reg Q0)as(End&Qend&Move).
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(YfuL en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 YhpX)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 YhpX)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcHc.
