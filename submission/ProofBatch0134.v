From Candidate Require Import ProofBatch0076 ProofBatch0073 ProofBatch0070 ProofBatch0069 ProofBatch0056 ProofBatch0053 ProofBatch0047 ProofBatch0034 ProofBatch0001 ProofBatch0039 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0051 ProofBatch0054 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0006 ProofBatch0003 ProofBatch0024 ProofBatch0046 ProofBatch0028 ProofBatch0075 ProofBatch0059 ProofBatch0021 ProofBatch0018 ProofBatch0067 ProofBatch0055 ProofBatch0029 ProofBatch0074 ProofBatch0037 ProofBatch0060 ProofBatch0052 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0023 ProofBatch0035 ProofBatch0065 ProofBatch0072 ProofBatch0020 ProofBatch0041 ProofBatch0117 ProofBatch0095 ProofBatch0045 ProofBatch0014 ProofBatch0119 ProofBatch0133 ProofBatch0061 ProofBatch0038 ProofBatch0124 ProofBatch0064 ProofBatch0122 ProofBatch0090 ProofBatch0092 ProofBatch0082 ProofBatch0091 ProofBatch0123 ProofBatch0120 ProofBatch0121 ProofBatch0089 ProofBatch0081 ProofBatch0116 ProofBatch0062 ProofBatch0036 ProofBatch0010 ProofBatch0005 ProofBatch0058 ProofBatch0057 ProofBatch0063 ProofBatch0043 ProofBatch0009 ProofBatch0078 ProofBatch0118 ProofBatch0088 ProofBatch0019 ProofBatch0128 ProofBatch0071 ProofBatch0105 ProofBatch0025 ProofBatch0077 ProofBatch0084 ProofBatch0032 ProofBatch0050 ProofBatch0102 ProofBatch0096 ProofBatch0111 ProofBatch0083 ProofBatch0085 ProofBatch0104 ProofBatch0106 ProofBatch0093 ProofBatch0130 ProofBatch0113 ProofBatch0114 ProofBatch0079 ProofBatch0132 ProofBatch0129 ProofBatch0087 ProofBatch0042 ProofBatch0080 ProofBatch0103 ProofBatch0112 ProofBatch0115 ProofBatch0126 ProofBatch0125 ProofBatch0004 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066.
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
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Qcgb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QG QN QJ QaT Qau Qas Qab QaP.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QEm.
Import QHm Qiz.
Import extra.
Import SiteTracker QbL.
Import Qb30 QHm QqP QG QJ QN QT Qak QbY Qab Qiz Qas QaM.
Import Parameters.
Import Qas Qak QG QN QT QJ QHm.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QIS Qc7.
Import Qb30.
Lemma YioX {F}(p x y:state 64 F):code p=Yi ->child_run Yf4 p YtI x ->child_run Yf4 p YtI y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,QJ.entry_call p(strlit "check_transaction")Yaew YtI ls rt ->False).
{ intros ls rt(vs&Args&Look&_).
pose proof(Yak p _ _ _ _ _ _ _ _ M ProofBatch0076.Qb30.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold Yf4 in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh|- _=>destruct(YdWx _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qcgb.
Module Qcgc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QaJ QUb.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Q0I Q8l Q55 QU6 Q7u Qbw.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z QIm Qb30 QxO.
Local Abbreviation mark:=(Yfv "acct").
Definition second_account_site:=match first_before mark Ye0 YtI with Some q=>q|None=>Skip end.
Import Qb33 Qb32 QVw Qdj QcEt Qb2r Qb2q.
Import QcQD QcQE QfJ Qco.
Theorem YioY input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\ (forall storage,w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb33.shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YIp p s Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce(Ycc s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Ycc z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
intros storage Above Empty.
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End Qcgc.
Module Qcgd.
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
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import Q7Z Q7f QaM ProtectedGlobal Qak QEm.
Import Qkp Q8J QHm Qiz Qp9 Q8l Qbo Q7u QaV.
Import extra.
Import Q5r Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2z Qb2j QIm Qbs QbXr QaE Qdj QcEp Qb33 QRA Qs6 Qey QcV QVw Qb2y QbXR.
Local Abbreviation cut:= (before_mark Ye0 Yqg).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YQt allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YrG balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YrG balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Import QcQE QfJ QcgV Qco.
Local Abbreviation watch:=(Yaw(F:=HostMemory.HostMemory)).
Theorem YioZ input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wedit Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Ycc u v Fr Wu)]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j Ye0 Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(YioR input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec Wu)]. exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(YIp en z Data Dom Byte Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
End Qcgd.
Module Qcge.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qau Qay Qas Qab QU QcX QaP.
Import panLang.
Import Qaw QT QaJ QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Q55 Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm QgF Qbg QaW QcEh Q8N QVw Qag Qez Qa7 QHm QbXX QqP QbXr Qb2n QcFJ QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qab Qoy Qiz Qas Qe3 QaM.
Import Parameters.
Import Qe3 Qc4 Qas Qak QG QN QT QJ Qaf QQ QY Qai Qoy QHm QcFD QcFC.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QcHs Qco.
Import QbXR QcY QVw Qcgb Qcgc Qcgd.
Definition Yioa(start:state 64 HostMemory.HostMemory)lower:=forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw s ->Yaw t.
Theorem Yiob input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->child_run Yf4 p YtI bound ->Yaw bound ->Yioa start lower ->Yaw e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YelD input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(E:bound0=bound)by exact(YioX p bound0 bound(YJ _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(YioY input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal. }
destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key).
refine(proj2(YioZ input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)_(conj Lq(conj Cq Eq))Mq)).
intros balance u v r R Jv ArgName(LayEd&ScanEd&EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd).
Qed.
End Qcge.
Module Qcgf.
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
Import QgV Qai QJ QN QG QmJ QcgZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QcHs Qg2 QaM.
Import QJ.
Import Qcge.
Definition Yioc(start:state 64 HostMemory.HostMemory)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y7a start pre m env first lower bs pl rows n bo arr ws cells ->YcO pre bs.
Definition Yiod start lower:=Yioc start lower/\Yioa start lower.
Lemma Yioe input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yiod start lower ->YioV start lower.
Proof.
intros D start U P(Index&Edit)pre m env first bs pl rows n bo arr ws cells Path.
split;[exact(Index pre m env first bs pl rows n bo arr ws cells Path)|].
intros p Head Tail Time bound Edge Post Live.
exact(Yiob input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Live Edit).
Qed.
End Qcgf.
Module Qcgg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qas Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Qbj QT.
Import QaM QwH ProtectedGlobal Qak QEm.
Import QHm Qiz Qfn Qbw.
Import extra.
Import SiteTracker QbL Qcb.
Import QbXR Qaan QbXS QxO Qbs QVw Qb32 QcEi.
Import QcQD QfJ QcQC Qco.
Theorem Yiof input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrG balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw s ->exists mid fin,reached(YrG balance)s YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcK bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ Yaw mid/\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrG balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Ycc s en eq_refl Links)Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgO1 b balance).
{ intros Bal x X;apply(YgO4 start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhk7 _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y18 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+refine(Y8v b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht ltac:(lia)Dm Be _(Ycc z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yn z hh)in Hh;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Old x Ex).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yekw bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End Qcgg.
Module Qcgh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau QbC Qbi Qa8 QcN Q8z QtD Qlc Qcy Qfk Qbl QTC Qbh Q7s.
Import Qcq QcP QbG QcA QdJ Qg2.
Import Qco QaE.
Lemma Yiog bs pl rows n bo arr tx log builder:YdF(YbC bs pl rows n log bo arr builder tx)tx log YP.
Proof. left;right;right;right;left;right;auto. Qed.
Lemma Yioh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YP<=w2n a) ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaV s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybq s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell| | |]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrw t hp stop q Grow);apply(YeU s t hp q R Dom Byte).
assert(O:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
pose proof(Apart _ _ _ _(Yiog bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YU in Outside;apply Keep;lia.
Qed.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yioi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (exists hp stop,Yn s hp/\Yn t stop/\w2n hp<=w2n stop) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n log \/w2n log+YP<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(Older hp _ H);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(Yioh s t bs pl rows n bo arr tx log builder hp stop false spec r Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Yioh s t bs pl rows n bo arr tx log builder hp stop true _ q Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qcgh.
Module Qcgi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit Qa0 Qae Qaa QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QcEk QkY QJC QT Qe3 Qab QJ QU Qay QaT Qac.
Import Qcgh Qb3L QfJ Qco.
Theorem Yioj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yaw s ->Yaw t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run Links.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y0w(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(Ycc fin t Frame).
refine(YemR bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _ ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body).
refine(Yioi s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia) (ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
apply Write;lia.
Qed.
End Qcgi.
Module Qcgj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ Qay QaT QDH Qa0 QaA.
Import extra.
Import Qcgi Qco QfJ.
Theorem Yiok {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YFd TransactionWrite expr out,s)=(None,t) ->Yaw s ->Yaw t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run Links.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YFe TransactionWrite)=Some(ValWord tab))by(exact(YDf s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFe TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
apply(Ycc z(set_locals(locals s)z)eq_refl).
exact(Yioj en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body(Ycc s en eq_refl Links)).
Qed.
End Qcgj.
Module Qcgk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEK QaE Qit QbC Qa0 QZ.
Open Scope N_scope.
Import Qau Qa8 Qe3 QdB QQ.
Import Parameters.
Import QIE.
Import Ast.
Import QJC QT Qe3 Qab QJ QU Qay QaT QDH QaD Qa0.
Import extra.
Import QcEn Q8l QbPu Q1F Qdj Qaar Qaj Qaan QSv QaD QcG QhJ.
Import Qcgj QcQE QfJ Qco.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition Yiol(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl s tx 32=Word storage/\ Yep s storage.
Theorem Yiom(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->Yiol s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Yaw s ->Yiol t/\Yaw t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=Yaw(F:=F)).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\Yiol v/\kept v).
assert(Get:forall u,P u ->Yiol u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold Yiol,Yep,Yl in*;rewrite Mem,Gl;auto 9|].
exact(YIp v u Data Dom Byte W). }
assert(Build:forall u,mapped u ->Yiol u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd3E P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg1r P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold Yiol,Yep;rewrite Root;auto 8|].
exact(Yiok u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y3u u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRv u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma Yion(u v:state 64 F):Yj v=Yj u ->Yiol u ->Yiol v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yj v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yj v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yj v))(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl(Yj v)tx 32=Word storage/\Yep(Yj v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem Yioo(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->Yiol s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxN,s)=(Some(panSem.Return ret),t) ->Yaw s ->Yiol t/\Yaw t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAB(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3K s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(Yiom en fin val rv Me Low Past Tx Floor Cell Buf Code Q(Yion s en Entry Inv)A V Body(Ycc s en Entry Links))as(I&W).
pose proof(eq_trans(Ykd _ _ _ _ End)Exit)as Last.
split;[exact(Yion fin t Last I)|].
exact(Ycc fin t Last W).
Qed.
End SenderCommit.
End Qcgk.
Module Qcgl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qah Qai QQ QG QN QJ QY QaT Qau Qas Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import QaM ProtectedGlobal QEm.
Import QHm Qiz Q7u.
Import extra.
Import SiteTracker QbL.
Import Qbs QbXr Qun.
Import Qcge Qcgg Qcgk QfJ.
Theorem Yiop input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yioa start lower.
Proof.
intros D start U P out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut Links.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yiof input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut Links)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Ywd input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(Yioo bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)as(Ifin&W).
exact(Ycc fin t Exit W).
Qed.
End Qcgl.
Module Qcgm.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QaM.
Import QJ.
End Qcgm.
Module Qcgn.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QaM.
Import QJ.
Import Qiz.
End Qcgn.
Module Qcgo.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QaM.
Import QJ.
Import Qiz.
End Qcgo.
Module Q4F.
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
Import QgV QJ QN QmJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Q4F.
Module Qcgp.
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
Import Qb68 Qb8 QU Qb65 Qb66 QaX QQ Qdy QSN Qaf QJ QN SiteTracker Qiz Qk7.
Import QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Yioq:=spine_route Yeuu YaO.
Local Example pointer_after_beacon:unique_route Yioq Yeuu YaO Yeur/\ preserved_slot_route(strlit "pl")Yioq YaO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yior {F}(start b:state 64 F)pl table count payload:mapped start ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Yeuw start table count payload ->payload=pl.
Proof.
intros M R Pl(t&bs&At&Cell&_).
destruct pointer_after_beacon as[Origin Slot].
destruct(YeW _ _ _ _ _ _ Origin(proj1 M)At)as(other&Hit&Path).
pose proof(Yfo start other b(proj1 M)Hit R)as ->.
unfold Ya in Cell,Pl.
rewrite(YL0 _ _ _ _ _ _ _ Origin Slot(YJ _ _(proj1 M)_ _ R)Path),Pl in Cell.
now injection Cell.
Qed.
End Qcgp.
Module Qcgq.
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
Import Qcq QxR QZ Qag QQw QQ1 Q8c Qaa QaE Qw8 Qng Qb2x QMX QT4 QN Qat Qau QaT Qae Qa0 Qco.
Open Scope N_scope.
Lemma Yios {F}(en z:state 64 F)result:code en=Yi ->evaluate(YsD,en)=(result,z) ->FLOOKUP(globals z)journal_key=FLOOKUP(globals en)journal_key/\ FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr").
Proof.
assert(Ok:Yeec Yeld[journal_key;strlit "heap_ptr"]YsD=true)by(vm_compute;reflexivity).
intros C Run;unfold Yeec in Ok;cbn[List.forallb]in Ok.
apply Bool.andb_true_iff in Ok as(A&Rest);apply Bool.andb_true_iff in Rest as(B&_).
apply Bool.andb_true_iff in A as(Cl&Sf);apply Bool.andb_true_iff in B as(Cb&Sb).
split;[exact(Yap _ _ Cl(YsD,en)C Sf _ _ Run) |exact(Yap _ _ Cb(YsD,en)C Sb _ _ Run)].
Qed.
Local Opaque evaluate guestAst Yi.
Lemma Yiot {F}(e site:state 64 F)bs pl rows count bo arr tx log builder:Ya3 e bs pl rows count bo arr tx log builder ->Yaw e ->w2n bs<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->FLOOKUP(globals site)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n bs<=w2n a ->memory site a=memory e a) ->YzY e tx log ->YzY site tx log.
Proof.
intros(hp&_&_&Ptr&_&_&_&Bound&Bs&Ts&_)Links Low Below Key Hp D B Mem(Old&n&Count&Room&Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Last:Yn site hp)by(unfold Yn;rewrite Hp;exact Ptr).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a)by auto.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeXg e site tx log hp n hp n Ptr Count(N.le_refl _)Old Last(N.le_refl _)Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&_&H).
pose proof(Yuo e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yq r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YC in In;apply Keep;lia.
+intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcgq.
Module QL9.
Import QcY QT.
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
Import QcgV Qcgd QfJ QcQE Qbc Qh1 QRA QxR Qcb Qey Qkp Qe3 QZ QU Qdj Qaw QIm Qan Qbo Qah QaXf QaJ QaE QdP QaM QQ QIE Qb2y Q8l QcEp Qb33 QVw QJC Qac Qai QJ QaV Qab Qcgq QMX Qs6 QY QN Qat QbXR QbXr SiteTracker QG Qay Qak Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import extra.
Local Abbreviation cut:= (before_mark Ye0 Yqg).
Local Abbreviation edit_name:=Qcgd.edit_name.
Local Abbreviation allowed:=Qcgd.allowed.
Local Abbreviation edits_checked:=Qcgd.edits_checked.
Local Abbreviation edits_bound:=Qcgd.edits_bound.
Definition YeG {F} tx log(s:state 64 F):=Yaw s/\YzY s tx log.
Theorem Yiou input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) -> (forall u v rv,reached Yf4 price YsD u ->YcK bs pl rows n bo arr tx log buf regions u ->withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor ->evaluate(YsD,u)=(Some(panSem.Return rv),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->forall b len a,regions b len ->YC b len a ->memory v a=memory u a) ->w2n bs<=w2n log ->w2n log+YP<=w2n tx -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->YeG tx log u ->YeG tx log v) ->inv s ->YeG tx log s ->inv e/\YeG tx log e/\ (forall b len a,regions b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory e a=memory s a).
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Workspace Blob LowJ EndJ0 Wedit Init StartW.
set(kept:=fun u:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory u a=memory s a).
set(pair:=fun u=>inv u/\YeG tx log u/\kept u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu&Prior);split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal memory Fr:memory v=memory u);exact(Prior b len a Reg InA Gap)];split;[exact(Ycc u v Fr(proj1 Wu))|refine(Yiot u v bs pl rows n bo arr tx log _(proj1 Lu) (proj1 Wu)LowJ EndJ0 _ _ _ _ _(proj2 Wu));try intros;rewrite ?(f_equal globals Fr:globals v=globals u),?(f_equal memory Fr:memory v=memory u);try reflexivity;[exact(f_equal memaddrs Fr)|exact(f_equal be Fr)]]]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j Ye0 Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu&Prior).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))Workspace SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|split;[|intros b len a Reg InA Gap;exact(eq_trans(Words b len a Reg InA Gap)(Prior b len a Reg InA Gap))];exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(Yios en z _(proj1 Me)Exec)as(Key&Hp).
split;[|split;[|intros b len a Reg InA Gap;exact(eq_trans(Blob en z val Inner L Scan Exec High b len a Reg InA)(Prior b len a Reg InA Gap))];split;[exact(YioR input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec(proj1 Wu))|exact(Yiot en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0 Key Hp Dom Byte High(proj2 Wu))]]. exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
pose proof(f_equal snd Data:globals z=globals en)as Gl.
split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal fst Data:memory z=memory en);exact(Prior b len a Reg InA Gap)];split;[exact(YIp en z Data Dom Byte(proj1 Wu))|exact(Yiot en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0 ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte ltac:(intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity) (proj2 Wu))]]. split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init(conj StartW(fun _ _ _ _ _ _=>eq_refl))))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
Theorem Yiov input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) ->w2n bs<=w2n log ->w2n log+YP<=w2n tx -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->YeG tx log u ->YeG tx log v) ->inv s ->YeG tx log s ->inv e/\YeG tx log e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR LowJ EndJ0 Wedit Init StartW.
destruct(Yiou input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(intros en nib At Nib NB b len O;specialize(FloorR b len O);lia)ltac:(intros u v rv At Layout Scan Run High b len a O CellA;apply High;specialize(FloorR b len O);unfold YC in CellA;lia)LowJ EndJ0 Wedit Init StartW)as(Result&Links&_).
exact(conj Result Links).
Qed.
End QL9.
Module Qcgr.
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
Import Qcx Qag Qav Q8c QazX Qbo QaE Qng QII QbH Qd2 Qb33 Qoy Qc4 QJ QMX QKX QN QDe QaT Qae QA4 Qa0 Qhf Qco.
Open Scope N_scope.
Local Definition Yiow(p:prog 64):=match p with|Seq Skip(Dec k _ _ _) =>bool_decide(k=strlit "blob_gas_fee") |_=>false end.
Local Definition Yiox:=before_mark Yiow(Ydn false).
Local Definition Yioy:=Eval vm_compute in fwd_iter 28(Qd2.callees Yiox).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))Yioy.
Lemma Yioz:List.forallb(Qag.entry_ok journal_key fee_member)(functions guestAst)=true/\ keeps_key journal_key fee_member Yiox=true/\ List.forallb(YaF Yiow YyO)(functions guestAst)=true/\ checked_spine Yiow YyO(Ydn false)=true/\ Yiow Yqg=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem Yip0 {F}(pre mid q:state 64 F):code pre=Yi ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->reached(Ydn false)mid Yqg q ->FLOOKUP(globals q)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run To.
pose proof(YfB _ _ _ _ C(seq_right_run _ Skip _ _ Run))as Cm.
destruct Yioz as(Closed&Rule&Ex&Check&Mark).
pose proof(YWj _ _ Ex _ Check _ _ _ Cm To Mark)as Way.
destruct(YfM _ _ _ _ _ Way)as(t&Ev&E).
rewrite<-(f_equal snd E:globals t=globals q).
exact(eq_trans(Yap _ _ Closed(Yiox,mid)Cm Rule _ t Ev) (YeZh pre mid C Run)).
Qed.
Lemma Yip1 {F}(pre mid q:state 64 F)bs tx log:code pre=Yi ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->reached(Ydn false)mid Yqg q ->FLOOKUP(globals q)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals q)(strlit "ts")=Some(ValWord tx) ->w2n log+YP<=w2n tx ->Yaw q ->YzY q tx log.
Proof.
intros C Run To Bs Ts End Links.
pose proof(Yip0 pre mid q C Run To)as Zero.
destruct(Links bs tx Bs Ts)as(Floor&Linked&_).
split.
- intros hp count Ptr Name off I;rewrite Zero in Name;injection Name as<-.
assert(Spec:exists r,List.In r tx_rows/\record_offset r=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32) |exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;try reflexivity;cbn[tx_rows List.In];tauto. }
destruct Spec as(spec&Member& <-).
destruct(Linked spec Member)as(h&r&H&Slot&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Floor spec _ Member Slot)as Low.
exists r;exact(conj Slot(conj Ready(conj(YJ3 q hp log r Ready ltac:(lia)) (YeJP q log hp r)))).
- exists(n2w 0);exact(conj Zero(conj(N.le_0_l _)(YeJf q log _))).
Qed.
End Qcgr.
Module Qcgs.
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
Import Qcgb QcHs Qcgc QgF Qcb Qez Qkp Qe3 QT Qag QU Qaw QIm Qan QcFC QaW Qah QaJ Qa7 QaE Qbg QaM QQ QcY QIE Q8N QcFD Q55 QUb QcEh Qb2n QVw Qun QJC Qai QcFJ Qoy Qaf Qc4 QJ QL9 Qcgr QY QN Qat QbXR QbXr QG Qay Qak Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Yip2(start:state 64 HostMemory.HostMemory)lower:=forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price(YrG balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->Yil tx storage s ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n bo ->YeG tx log s ->YeG tx log t.
Theorem Yip3 input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->child_run Yf4 p YtI bound ->Yaw bound ->Yip2 start lower ->forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->YeG tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YelD input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(E:bound0=bound)by exact(YioX p bound0 bound(YJ _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(YioY input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal. }
destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Ywd input ctxt s0 k out _ q bs scratch D Ro(reached_trans _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(Yip1 pre m q bs tx log PreCode Fresh(reached_trans _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
assert(StepEdit:forall balance u v r,reached Yf4 p(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key -> (YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\Yil tx storage u) ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->YeG tx log u ->YeG tx log v).
{ intros balance u v r R Jv ArgName(LayEd&ScanEd&EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd ltac:(lia)LogEnd).
}
destruct(Yiov input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)ltac:(lia)ltac:(lia)StepEdit(conj Lq(conj Cq Eq)) (conj Mq Old))as((((_&_&_&_&_&_&_&_&_&Te&_) &_) &_) &FinalLinks).
intros tx0 log0 T0 J1.
rewrite Te in T0;injection T0 as<-.
rewrite(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))in J1;injection J1 as<-.
exact FinalLinks.
Qed.
End Qcgs.
Module Qcgt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qbl Qas Qe3 QZ QT QU Qaa QcP Qb51 QaE Qw8 Qng Qb3K QQ Qbh QIE QbqT QbG ProtectedGlobal Qcy QMX QaK QN Qat Qau QaT Qae QbC Qa0 QcN QcA Qco QhD.
Import Qlc Qa8 QMq QKX Qfk.
Open Scope N_scope.
Lemma Yip4 {F}(s:state 64 F)hp row key next arrays:w2n hp<=w2n(array_keys arrays) ->YZU hp row key ->YaR s next(YdP row arrays) ->w2n hp<=w2n next ->YZU next(YdP row arrays)key.
Proof.
intros Start(stop&Ak&Az&End&Top&Apart)((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact(N.le_trans _ _ _ Top Start).
- left;cbn[YdP Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[YdP Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma Yip5(s t:state 64 F) (in_block:bool)row tab key value ret:YcK bs pl rows count bo arr tx log buf extra s ->Yaw s -> (in_block=true ->row=YaJ) ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YzY s tx log ->YzY t tx log.
Proof.
intros Layout;pose proof(proj1 Layout)as Active;destruct Layout as((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart).
intros Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Ydd s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,YcM key(record_key_size row)a ->exists b len,combined b len/\YC b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaR s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya9 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya9 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YemQ s t hp combined pre item post key value ret M Arg K V Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
intros(Hist&num&Count&Room&Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@YuO F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off FitO;unfold Yl;apply(proj2 Tframe);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Log:combined log YP)by(left;left;right;right;right;left;right;auto).
destruct(Range _ _ Log)as(_&_&LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt FitO.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply(W _ _ _ Log);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yn in H0,P;rewrite P in H0;injection H0 as<-.
rewrite Ct in C0;injection C0 as<-.
destruct(Hist hp num H Count off I)as(r&S&Tr&Away&Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->Yl t(YhD log i)o=Yl s(YhD log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yq item=Yq r))eqn:Match.
+apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya9 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(YdP item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
*intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(YdP item a)ltac:(apply in_elt))_ _ _ _ Log Seg).
*refine(YM0 s t log(w2n num)(w2n num)hp stop item(YdP item a) (N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(YeJN hp item ky stop Region(proj1 Span)).
-- exact(Yip4 t hp item ky stop a Fresh Region New(proj1 Span)).
+assert(Ne:Yq item<>Yq r)by(intro E;assert(Bb:bool_decide(Yq item=Yq r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YM0 s t log(w2n num)(w2n num)hp stop r r(N.le_refl _)eq_refl KeyFrame(fun k R=>YeJN hp r k stop R(proj1 Span))Saved))].
apply(Yrw t hp stop r(proj1 Span));apply(YeU s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec&Mem&Eq).
destruct(Ybq s tx _ fresh spec Tx Mem)as(xs&q&ys&E& ((_&Gq) &_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yl s tx(record_offset spec)=Word(Yq q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya9 s hp hp r q(proj1 Tr) (YaQ s hp q(proj1(proj1 Group q InQ))));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb&ky&val&Cell&K0&V0&off&I&D&Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End OrdinaryMarks.
End Qcgt.
Module Qcgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QeF QfJ QcX Qbl Qas Qe3 QZ QT QU QqS QcP Qng QII QaL QQ QIE QJC Qava QbG QJ Qab QL9 QMX Qcgt QKX QN Qat Qau Qay QaT Qae QbC Qa0 QcN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YCm {F}(s t:state 64 F)tx log:Yj t=Yj s ->YzY s tx log ->YzY t tx log.
Proof.
intros Frame(Old&n&Count&Room&Target).
split.
- intros h c H C off I.
change(Yn(Yj t)h)in H.
change(FLOOKUP(globals(Yj t))journal_key=Some(ValWord c))in C.
rewrite Frame in H,C.
destruct(Old h c H C off I)as(r&Sl&Ready&Apart&Keys).
exists r;split;[change(Yl(Yj t)tx off=Word(Yq r));rewrite Frame;exact Sl|].
refine(conj(YiL s t h r Frame Ready)(conj Apart _)).
change(YlN(Yj t)log(w2n c)h r);rewrite Frame;exact Keys.
- exists n;split;[rewrite(f_equal globals Frame:globals t=globals s);exact Count|].
split;[exact Room|].
change(Yty(Yj t)log(w2n n)(fun tab _=>exists off,List.In off[16;48;64] /\Yao(Yj t)tx off tab)).
rewrite Frame;exact Target.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Lyt:= (YcK bs pl rows count bo arr tx log buf extra).
Lemma Yip6(s t:state 64 F)addr ret:mapped s ->Lyt s ->Yaw s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YzY s tx log ->YzY t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
assert(Le:Yaw ent)by exact(Ycc s ent En Links).
apply(YCm fin t tx log Exit).
exact(Yip5 bs pl rows count bo arr tx log buf extra ent fin true YaJ(Yq item)addr(n2w 1)v L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body(YCm s ent tx log En Old)).
Qed.
Lemma Yip7(s t:state 64 F)addr:mapped s ->Lyt s ->Yaw s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yec 8 "addr",s)=(None,t) ->YzY s tx log ->YzY t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
assert(Le:Yaw ent)by exact(Ycc s ent En Links).
apply(YCm fin t tx log Exit).
exact(Yip5 bs pl rows count bo arr tx log buf extra ent fin false row(Yq item)addr(n2w 1)v L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body(YCm s ent tx log En Old)).
Qed.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YC b len a ->memory t a=memory s a).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Theorem Yip8(s t:state 64 F)addr rv:mapped s ->Lyt s ->scan s ->YeG tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr -> (forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->YeG tx log u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->Lyt v/\scan v/\YeG tx log v) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Lyt t/\scan t/\YeG tx log t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\YeG tx log u)_ _ _ s t addr rv M(conj L(conj C Links))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(Lyt(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Ycc u v Frame(proj1 W))(YCm u v tx log Frame(proj2 W))).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YemT bs pl rows count bo arr tx log buf extra u v key Mu Lu(proj1 W)K Covered Mark)(Yip7 u v key Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YemS bs pl rows count bo arr tx log buf extra u v key r Mu Lu(proj1 W)K Covered Mark)(Yip6 u v key r Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v r Here(Lu&Cu&W)Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End Qcgu.
Module Qcgv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QfJ QcQE Qcgj QaD Qe3 QZ QT Qaan QU Q1F Qdj QaE QQ QIE Q8l QcEn QJC Qab Qaj QL9 Qcgq QMX Qcgu QhJ Qaar Qay QaT QbC Qa0 QbPu QSv QDH QcG.
Open Scope N_scope.
Import Parameters.
Import Ast.
Import extra.
Definition Yip9 {F}:=forall(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value,mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YFd TransactionWrite expr out,s)=(None,t) ->YeG tx log s ->YzY t tx log.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Hypothesis Writer:Yip9(F:=F).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition YipA(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl s tx 32=Word storage/\ Yep s storage.
Theorem YipB(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->YipA s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->YipA t/\YeG tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=YeG(F:=F)tx log).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\YipA v/\kept v).
assert(Get:forall u,P u ->YipA u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold YipA,Yep,Yl in*;rewrite Mem,Gl;auto 9|].
split;[exact(YIp v u Data Dom Byte(proj1 W))|].
exact(Yiot v u bs pl rows n bo arr tx log _(proj1 Lv) (proj1 W)ltac:(lia)ltac:(lia)ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte ltac:(intros;rewrite Mem;reflexivity) (proj2 W)). }
assert(Build:forall u,mapped u ->YipA u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd3E P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg1r P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold YipA,Yep;rewrite Root;auto 8|].
split;[exact(Yiok u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write(proj1 W))|].
exact(Writer u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y3u u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YRv u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma YipC(u v:state 64 F):Yj v=Yj u ->YipA u ->YipA v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yj v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yj v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yj v))(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yl(Yj v)tx 32=Word storage/\Yep(Yj v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem YipD(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->query_owned extra key ->YipA s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(YxN,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->YipA t/\YeG tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaE _ _ s t ret(eq_refl:falls_through(YAB(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3K s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YipB en fin val rv Me Low Past Tx Floor Cell Buf Code Q(YipC s en Entry Inv)A V Body(conj(Ycc s en Entry(proj1 Links))(YCm s en tx log Entry(proj2 Links))))as(I&W).
pose proof(eq_trans(Ykd _ _ _ _ End)Exit)as Last.
split;[exact(YipC fin t Last I)|].
exact(conj(Ycc fin t Last(proj1 W))(YCm fin t tx log Last(proj2 W))).
Qed.
End SenderCommit.
End Qcgv.
Module Qcgw.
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
Import Qcq QZ QQw QQ1 Qaa QaE Qw8 Qng QMX QT4 QN Qat Qau QaT Qae Qa0 Qco.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YipE {F}(e site:state 64 F)bs pl rows count bo arr tx log builder hp top:Ya3 e bs pl rows count bo arr tx log builder ->Yaw e ->w2n bs<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a) ->YzY e tx log ->YzY site tx log.
Proof.
intros(h&_&_&Ptr&_&_&_&Bound&Bs&Ts&_)Links Low Below Key H Last Grow D B Keep(Old&n&Count&Room&Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as Eq;subst h.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeXg e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&_&Upper).
pose proof(Yuo e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yq r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YC in In;apply Keep;lia.
+intros i off Lt Fit;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcgw.
Module Qcgx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QwH QcQD QfJ QcQC Qbw Qcb Qas Qe3 QT Qaan QU Qan Qbj Qah QaE QQ QcY QIE Qb32 QJz QVw QxO QJC Qac Qai QJ QbXS Qab QL9 Qcgq Qcgw QMX Qfn QY QN QbXR QcEi QG Qay Qae Qak Qco Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import extra.
Definition YipF(start:state 64 HostMemory.HostMemory)lower:=forall s t bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv,reached QG.entry_call start(Yh guestFn_get_account)s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YzY s tx log ->YzY t tx log.
Theorem YipG input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YrG balance)s -> (forall en nib,reached Yas out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(YrG balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YipF start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log s ->exists mid fin,reached(YrG balance)s YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcK bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ YeG tx log mid/\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage s ->Yil tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Getter LowJ HighJ(Links&J0).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YrG balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Ycc s en eq_refl Links)Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Je:YzY en tx log).
{ exact(Yiot s en bs pl rows n bo arr tx log _(proj1 Layout)Links ltac:(lia)HighJ eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)J0). }
pose proof(Getter en z bs pl rows n bo arr tx log buf cell dir floor regions nib key value(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Ycc s en eq_refl Links)Q Name Get ltac:(lia)LowJ HighJ Je)as Jz.
assert(Amount:YgO1 b balance).
{ intros Bal x X;apply(YgO4 start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Yhk7 _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y18 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+split;[|refine(YipE z mid bs pl rows n bo arr tx log _ h top Group Kz ltac:(lia)HighJ _ Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)Jz);rewrite G,FLOOKUP_UPDATE;reflexivity].
refine(Y8v b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht ltac:(lia)Dm Be _(Ycc z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yn z hh)in Hh;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Old x Ex).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yekw bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End Qcgx.
Module Qcgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcQC QcX Qas Qe3 Qwt Qeu Qwq QT Qag QU Qan Qah QaE Qng QQ QcY QIE QJz QJC Qac Qai Qaf QJ QL9 Qcgw Qcgu QY QN QG Qay QaT Qae Qqu Qhp QhG Qjb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YipH input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->w2n bs<=w2n log ->w2n log+YP<=w2n tx ->YcK bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ (YeG tx log en ->YeG tx log last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut LowJ EndJ.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkF en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeCz input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Yvv en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeD2 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd6C input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y18 en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros(Links&OldJournal);split.
2:{ assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
exact(YipE en last bs pl rows n bo arr tx log builder hp next G Links LowJ EndJ(Yap _ _(proj1 Check)(after_block_read,en)C(proj2 Check)_ _ Run) (proj1 Dir)(proj1 Out)Grow Dom Byte Old OldJournal). }
refine(Y8v en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte _ Links).
intros h0 x Ph;unfold Yn in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YipI input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n bs<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ YeG tx log t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C LowJ EndJ Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(Yip8 bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YefD Here));exact Nib. }
destruct(YipH input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia)LowJ EndJ)as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End Qcgy.
Module Qcgz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QwH QfJ QaD Qe3 QT Qag QU Qaw Qah Qng QQ QIE Qac QbB Qaf QJ Qab Qcgw Qcgx Qcgu Qcgy Qfn QhJ QN QtL QG QGR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Local Abbreviation account:= (Yh guestFn_get_account).
Theorem YipJ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YipF(set_clock k s0)lower.
Proof.
intros D s t bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut LowJ EndJ Old.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcK(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwS in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YipI input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce ltac:(lia)EndJ(conj(Ycc s en eq_refl Links) (YCm s en tx log eq_refl Old))Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Ycc z b eq_refl(proj1 Saved))as LbLinks.
pose proof(YCm z b tx log eq_refl(proj2 Saved))as Jb.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
apply(YCm mid t tx log Result).
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Jb].
assert(E:reached QG.entry_call start YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
assert(Check:List.forallb(Qag.entry_ok journal_key empty_account_family)(functions guestAst)=true/\ keeps_key journal_key empty_account_family YgN=true)by(vm_compute;split;reflexivity).
exact(YipE b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia)EndJ(Yap _ _(proj1 Check)(YgN,b) (YJ _ _(proj1 M)_ _ E) (proj2 Check)_ _ Call)Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H)Jb).
Qed.
End Qcgz.
Module Qch0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ Qaw Qah QaJ QQ Qun Qac Qai Qcgv Qcgs Qcgz Qcgx Qcgu QY QN QbXr QG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import extra.
Theorem YipK input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yip9(F:=HostMemory.HostMemory) ->Yip2 start lower.
Proof.
intros D start U P Writer out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut LoJ EndJ Links.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YipG input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut(YipJ input ctxt s0 k lower D)LoJ ltac:(lia)Links)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Ywd input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(YipD bs pl rows n bo arr tx log buf cell dir floor regions key storage Writer mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)as(Ifin&W).
exact(conj(Ycc fin t Exit(proj1 W))(YCm fin t tx log Exit(proj2 W))).
Qed.
End Qch0.
Module Qch1.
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
Import Qbc QT QZ QaZd QaD QaX QaP Qaa QU Qbe QaE QaZc Qw8 QDB QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Import Qaa QMq Qbc QaD QT Qaan QU QaE Qw8 QQ QbL QJ Qab Qfn QN Qae Qad.
Import QKX Qaxd Qaao Qaxe QDB Qau QcN QZ Qaxj Qit Qyo Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaz5.
Theorem YipL {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->aligned 3 hp ->reached root start(YeJx deleting tail)s ->evaluate(YeJx deleting tail,s)=(Some(panSem.Return ret),t) ->exists bytes z fin,eval s Yd2u=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yy/\Yn z(Yab hp bytes) /\(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)(Yab hp bytes)outer) /\Yyo s z hp log/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)).
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold YeJx in At,Run.
destruct(YC8 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycyz _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yl mid(YhD log i)off=Yl s(YhD log i)off).
{ intros i off In Size;destruct(Yy7 log i ltac:(lia)Bound)as(Pos&End).
unfold Yl;apply W;left;rewrite Yo by lia;lia. }
destruct(YeXp root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Fz&Names& (Target&Copy&_) &Keep&Away).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yn;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|exact(eq_trans Names G)]].
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold Yd2m;destruct(Yy7 log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key&K0&Reg);exists key;split.
+rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+exact(YeJN hp outer key(Yab hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeJM s hp outer(Yab hp bytes)Row Align).
+unfold Yab;apply aligned_align.
+rewrite Id in T;rewrite<-(YeKE s hp outer bytes Row T Read);exact Span.
Qed.
Theorem YipM {F} root(start s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->aligned 3 hp ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top z fin,reached root start YGW z/\evaluate(YGW,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbO/\w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)top outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top).
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Yd2v b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2q b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Yd2v b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(YipL root start b last false YGW hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe&Older&Globals).
assert(Post:(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)(Yab hp bytes)outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes))).
{ split;[intros r Row Past;apply(Safe r(Yij s b hp r Mem Dom Byte Row));unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbJ _ _ _ _ Next')(eq_sym(YbJ _ _ _ _ At)))|split;[exact(eq_trans(Qyo.reached_byte_order _ _ _ _ Next')(eq_sym(Qyo.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End Qch1.
Module Qch2.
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
Import QT Qav Q8c Qw8 Qd2 QJ QN Qhf.
Open Scope N_scope.
Local Definition publication(p:prog 64):=match p with|Seq(Assign Global k _) (Seq(Call _ f _)_) => (bool_decide(k=strlit "journal_n") &&bool_decide(f=strlit "htab_set"))%bool|_=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(Qd2.callees(Yh guestFn_jset)).
Local Definition member f:=List.existsb(fun g=>bool_decide(f=g))calls.
Lemma YipN {F}(s u v:state 64 F):code s=Yi ->reached(Yh guestFn_jset)s YGW u ->reached(Yh guestFn_jset)s YGW v ->u=v.
Proof.
assert(Closed:List.forallb(YaF publication member)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Path:checked_spine publication member(Yh guestFn_jset)=true)by(vm_compute;reflexivity).
intros C A B;exact(Ycch publication member Closed _ s u v YGW Path C eq_refl A B).
Qed.
End Qch2.
Module Qch3.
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
Import QaD QZ QT QU QSf Qaa QaE Qch1 Qit Qaxq Qng Qaao QaL QQ QJ Qab QMX Qch2 QkY QN Qdm Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem YipO {F}(s t:state 64 F)hp tx log tab key val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->aligned 3 hp ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n hp ->Yao s tx 16 tab ->YzY s tx log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbO/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\Yyo s en hp log/\ YzY en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Slot(Hist&num&Count&CapN&Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Yd3A root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(YipM root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)as(top&other&_&Reach&_&_&_&_&_&Ph&Retained&Older&_).
pose proof(YipN s z other(proj1 M)Site Reach)as<-.
unfold Yn in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeKN root start s t hp log n tab ret(fun tb _=>exists off,List.In off[16;48;64] /\Yao s tx off tb)M H Fit ltac:(lia)J Cap Count T(ex_intro _ 16(conj(or_introl eq_refl)Slot))Targets At Run)as(_&zz&_&Reach2&_&_&_&_&_&_&NewTargets).
pose proof(YipN s z zz(proj1 M)Site Reach2)as<-.
pose proof Count as N.
destruct(YaE journal_increment(Seq Yd3B(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3B u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yd3B _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbO)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YeXi s z en tx log hp next n Hist Count H Older D B ltac:(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+change(FLOOKUP(globals z|+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite Yo by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb&ky&val0&Cell&K0&V0&off&I&Dom&Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
*assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
*change(Yl z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yl;rewrite Older;[exact Sl| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qch3.
Module Qch4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qcgh QfJ Qas Qe3 QZ QT QU Qaa QaE QaL QQ QIE QcEk QJC Qac QL9 QMX Qcgv Qcgt Qcgu Qch3 Qau Qay QaT Qae QbC Qa0 QaA QDH.
Open Scope N_scope.
Import Parameters.
Import Ast.
Theorem YipP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yao s tx 16 tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->YzY t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run(Links&Old).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(YipO s t hp tx log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V A ltac:(lia)TxFit Slot Old Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write&Je).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(YCm fin t tx log Frame).
refine(Yip5 bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _ ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body Je).
refine(Yioi s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia) (ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
apply Write;lia.
Qed.
Import extra.
Theorem YipQ {F}:Yip9(F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run(Links&Old).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yq item)in*.
assert(Dst:eval s(YFe TransactionWrite)=Some(ValWord tab))by(exact(YDf s "ts" tx 16 tab Ts Slot)).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFe TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
apply(YCm z(set_locals(locals s)z)tx log eq_refl).
exact(YipP en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body(conj(Ycc s en eq_refl Links)(YCm s en tx log eq_refl Old))).
Qed.
End Qch4.
Module Qch5.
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
Import QcHs QIm QaM Qai Qoy QJ QL9 Qcgs Qch0 Qch4 QN QG Qak Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem YipR input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->child_run Yf4 p YtI bound ->Yaw bound ->forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->YeG tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(Yip3 input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Links(YipK input ctxt s0 k lower D U P YipQ)).
Qed.
End Qch5.
Module QRp.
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
Import QcHs QT Qaw Qah QaM QQ Qai QJ QN QG QJb.
Open Scope N_scope.
Definition YCZ(start site e:state 64 HostMemory.HostMemory)lower:=Y03 start site e lower/\ exists pre mid first bs pl rows n bo arr ws cells,Y7a start pre mid e first lower bs pl rows n bo arr ws cells.
Local Opaque guestAst Yi.
  Import QMX Qch5 QcgR QcgY Qg2.
Theorem YipS input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->YcO pre bs ->forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->YzY e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YhqV start pre m e first lower bs pl rows n bo arr ws cells M(Yac _ _ _ D)U P Path Index)as Fresh.
destruct(YioJ input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)as(p&Head&Tail&Time&Live).
destruct(YioU input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)as(bound&Edge&Post&Links).
exact(proj2(YipR input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End QRp.
Module QuC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcXS QaP QJ QN SiteTracker Qak.
Import Qaya Qoy Qbg Qc7 Qe8 Qagl Qag Qav Qd2.
Open Scope N_scope.
Local Abbreviation fresh:=Qaya.fresh_tx_call.
Local Abbreviation rest:= (Ydn false).
Definition YipT:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"verify_stateless_new_payload"]).
Definition YipU:=Eval vm_compute in call_closure 5000[](Qd2.callees fresh).
Definition fresh_member f:=existsb(fun k=>bool_decide(k=f))YipU.
Example edit_room_checks:forallb(Qag.entry_ok(strlit "ts")YipT)(functions guestAst)=true/\ keeps_key(strlit "ts")YipT rest=true/\ YD7 rest=true/\ forallb(YaF YdUW fresh_member)(functions guestAst)=true/\ excludes_site YdUW fresh_member fresh=true/\ YdUW Yaf=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
End QuC.
Module Qwn.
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
Import Qas QaP QbM Qbv QJ Qj5 QN SiteTracker Qsi.
Open Scope N_scope.
Local Example wrapper_lookup:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst Ybe Yuf.
Import Qaj QaK QEf Qez Qag Qa7.
Lemma YipV {F}(s t:state 64 F)p r log:code s=Yi ->keeps_key(strlit "journal")Ydx p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals t)(strlit "journal")=Some(ValWord log).
Proof.
intros C Check Run J.
rewrite(Yap _ _(proj2(proj1 journal_globals_fixed)) (p,s)C Check _ _ Run);exact J.
Qed.
Definition YipW {F}(s:state 64 F)bo:=exists bs pl rows n arr tx log buf msg fence first,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Lemma YipX {F}(s t:state 64 F)bo:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YipW s bo ->YipW t bo.
Proof.
intros G D E(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&J&Tables).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first.
split;[rewrite(f_equal snd G:globals t=globals s);exact J|].
exact(Yzj s t _ _ _ _ _ _ _ _ _ _ _ _ G D E Tables).
Qed.
End Qwn.
Module Q3s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbw Qbc QT QU QaW2 QaW QdV Qax QeL QJ Qaj QcZ QN SiteTracker QcXP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import List.
Import ListNotations.
Definition YipY(args:list(exp 64)):=panLang.Call(Some(None,None))(strlit "create_ether")args:prog 64.
Definition YipZ:=QdV.invokes_name(strlit "create_ether").
Definition Yipa(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "create_ether") |_=>false end.
Import extra.
Lemma Yipb {F}(s t:state 64 F)x ret:code s=Yi ->Ya s(strlit "x")x ->evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C X E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YclH en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Ygp no_reads YhH Yia9 eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.
Definition Yipc f:=bool_decide(f=strlit "udiv_small5") ||arithmetic_reader 5 f.
Lemma Yipd {F}(s t:state 64 F)f args body ls rt rv:Yipc f=true ->code s=Yi ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->Yx t=Yx s.
Proof.
intros Check C Enter Run;apply Bool.orb_true_iff in Check as[Div|Read].
- apply bool_decide_spec in Div;subst f;destruct Enter as(vs&_&L&_);rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "udiv_small5")=Some([(strlit "x",One)],(Yh guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn L)as(x&_&Val& ->).
exact(Yipb(set_locals ls(dec_clock s))t x rv C Val Run).
- destruct(YAm _ _ _ _ _ _ _ _ Read C Enter Run)as(Mem&G).
unfold Yx;now rewrite Mem,G.
Qed.
Fixpoint credit_path(p:prog 64):bool:=match p with|Dec _ _ _ q=>credit_path q|DecCall _ _ f _ q=>negb(bool_decide(f=strlit "create_ether")) &&Yipc f&&credit_path q|Seq a(Seq b rest)=>Yipa a&&Yipa b&&match collect_sites YipZ rest with nil=>true|_=>false end|_=>false end.
End Q3s.
Module Q3t.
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
Import alignment.
Import QZ QT Qage QJ Qab Qaj Qwn QN Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition Y8a {F} bo(word:word_lab 64)(s:state 64 F):=YipW s bo/\Yl s bo 32=word.
Lemma Yipe {F} bo word(s t:state 64 F):Yj t=Yj s ->Y8a bo word s ->Y8a bo word t.
Proof.
intros E(Group&Slot);split.
- exact(YipX s t bo(f_equal(@Yx F)E) (f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Group).
- unfold Yl in*;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.
Lemma Yipf {F}(s:state 64 F)bo hp:YipW s bo ->Yn s hp ->w2n bo+72<=w2n hp.
Proof.
intros(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&_&h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
exact(proj2(proj2(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto)))).
Qed.
End Q3t.
Module Qch6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaI Qam QgF Qag Qaa QaP QbY Qak QeX QTQ Qc7 Qgn QaM Qab QXc QWG QcXK QcXM.
Definition Yipg(offset:N)(p:prog 64):=match p with|Store(Op asm.Add[Var Global _;Const off])_=>negb(w2n off=?offset) |_=>false end.
Definition Yiph offset p:=YdVz p|| ((YfCV p&&Yipg offset p) || (region_store true p|| (region_store false p||Yia3 p))).
Lemma Yipi {F}(en:state 64 F)bo offset(value:word_lab 64)p:offset+8<=88 ->code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<dimword 64 ->Yipg offset p=true ->YfCV p=true ->YGP Yaf en(fun st=>holds(Yja(bo+n2w offset)%w value)(memory st))p.
Proof.
intros Small C Bo BoundBo Different Mark;destruct(YfCX p Mark)as(off&op&xs& -> &Bound).
intros s t r At E Good Held.
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite<-(n2w_w2n off);apply YdJ;rewrite K;exact Bo. }
apply(holds_local(Yja(bo+n2w offset)%w value)(memory s)(memory t));[|exact Held];intros a ->.
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity. }
destruct(Yxx s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbQ _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n off)in Eq;rewrite !Yo in Eq by lia.
unfold Yipg in Different;apply negb_true_iff in Different;apply N.eqb_neq in Different;lia.
Qed.
End Qch6.
Module Qch7.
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
Import QaM QbM Qbv QJ Qa5 QN Qsi Q1f.
Open Scope N_scope.
Local Example receipt_invoke_path:prefix_target YnP[]Yuf=Some YcQ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst Ybe Yuf.
End Qch7.
Module Qch8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXc QaP QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition settlement_writer f:=bool_decide(f=strlit "create_ether").
End Qch8.
Module Qch9.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QT Qit QQ QJ Q3t QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Journal.
Context {F:Type}(root:panLang.prog 64)(start:state 64 F)(bo:word 64)(saved:word_lab 64).
Local Abbreviation P:=(Y8a bo saved).
Hypothesis Map:mapped start.
End Journal.
End Qch9.
Module Q36.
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
Import alignment.
Import QBJ Qf7 Qez Qag Qaw QaW Qah Qbg QQ QvC QHy Qai Qaf QJ Qch9 Q3t QY QN QG QcXQ Qak Qdh Qa7 Qcg Qa9 Qay Qby Qas QaK QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Definition Yipj {F}(s:state 64 F)bo:=exists bs pl rows n arr tx log buf msg fence first,Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ w2n log+YP<=w2n bo/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Yal bs tx/\FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) /\ w2n(YD bs)+64<=w2n bo.
Theorem Yipk input ctxt s0 k en bo lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->forall p u word,reached Yaf en p u ->Y8a bo word u ->Yipj u bo.
Proof.
intros D start U P Root Time Bo p u word Visit(Group&Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Yac _ _ _ D)as B.
destruct(YS7 _ _ start en lower ProofBatch0128.QcXQ.transaction_output_observer M B U P Root Time)as(other&init&Name&Init&Ptr&To);rewrite Bo in Name;injection Name as<-.
destruct(Ycxc start init bo M B Init Ptr)as(key&j&KeyLo&Below&Stable).
destruct(Stable _ _(reached_trans _ _ _ _ _ _ To Visit))as(J&Capacity&_).
destruct Group as(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Journal&Tables).
pose proof Tables as(hp&old&fresh&warm&H&A&Cap&Pos&X&Y&Z&Top&Bs&Ts&_).
rewrite Journal in J;injection J as<-.
destruct output_workspace_checks as(_&_&_&Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ To Visit))as Full.
destruct(YA3 input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog&Lo&Hi&Entry).
pose proof(YJ _ _(proj1 M)_ _ Reach)as Cs.
pose proof(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Cs(proj1(proj1 journal_globals_fixed))Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as<-.
pose proof(YlH bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base&BG&Sk).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj(conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Q36.
Module QchA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT QUl Qb0a Qav Qd2 Qbb QfO Qab QacV QJ QN Qau QaT.
Import QcXY Qag QaP.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Example clear_record_checks:forallb(entry_ok(strlit "ts")YiaO)(functions guestAst)=true/\ keeps_key(strlit "ts")YiaO clear_storage=true/\ forallb(entry_ok(strlit "sk_buf")YiaO)(functions guestAst)=true/\ keeps_key(strlit "sk_buf")YiaO clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaF Yeb3 in_clear)(functions guestAst)=true/\ reached_prefix_check Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeY(strlit "htab_set")=true/\YeY(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
End QchA.
Module QchB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC QZ QT QUl Qb0a QaE QQ Qac Qab QJ QmE QsM Qb0R QaK QHl QVo Qat Qau QaT Qae Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem Yipl {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YC bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y3h en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz3 s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low&Len&Top).
exact(Yla s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a Low ltac:(lia)ltac:(lia)((proj1(YfK _ _))Apart _ _ Own)Cell).
Qed.
Theorem Yipm {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->w2n log+YP<=w2n bo ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YC bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_&_&_&_&_&_&_&Bounds).
destruct(YZu en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yeau clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yz3 inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low&Len&Top).
assert(Disjoint:Yav(fun b len=>b=bo/\len=72)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YwH inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a(Yd3U row bo 72 a Disjoint Cell)).
unfold YC in Cell;apply Writes;[left;lia|lia].
Qed.
End QchB.
Module QchC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QZ QT Qag QUl QbMN QchA Qav Qec QaE QQ Qa9 Qd2 QfO QdK QEf Qaf Qaq QacV QJ Qeh Qab Qaj QchB QaK QN Qat Qay QbMS Qby QdJ Qak Qkh Qa0 QE7.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaF Yeb3 in_clear)(functions guestAst)=true/\ reached_prefix_check Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeY(strlit "htab_set")=true/\YeY(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem Yipn {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->w2n(YD bs)+64<=w2n bo ->w2n log+YP<=w2n bo ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->forall a,YC bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=YD bs)in*.
destruct(Yft5 en t ret(proj1 Map)Run0)as[Early|(caller&z0&last&value&At&Seen0&Entry&Eval&Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_&_&ClosedSk&RootSk).
exact(eq_trans(proj2(Yai _ _ ClosedSk _ _ _ _(proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,Yx v=Yx u ->P u ->P v).
{ intros u v Data Old;unfold P in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage en P Same _ _ Closed clear_storage Check en YJA caller(proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(YdD _(@Yb3 F 10)p Good u v out(YJ _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YJ _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ Live).
exact(@Yb3 F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcN u v(strlit "htab_set")args body ls rt out Code SetQuiet Call Run Flow)as(rv& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(Yfsv en u p(strlit "htab_set")args bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(Yzj u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(Yipl en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcN u v(strlit "sk_make")args body ls rt out Code KeyQuiet Call Run Flow)as(rv& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(YjT z v buf rv Code(Key z AtBody)ltac:(pose proof(w2n_lt bo);lia)Run)as(_&Words).
unfold P;rewrite Words.
*exact Live.
*right;unfold YC in Cell;lia. }
destruct(Yfsv en caller YJA(strlit "jdel")Y86 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At ltac:(split;reflexivity)eq_refl)as(Tables&_&_&_&Whole&_).
assert(TablesZ:R z0)by exact(Yzj caller z0 bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Tables).
assert(Outer:Yl z0 tx 32=Yl en tx 32).
{ change(Yl(Yj z0)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(YnC en z0 clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
change(memory(Yj t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yipm en z0 last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(Yj z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End QchC.
Module Q9r.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QZ QT QbMR QbMG QbMH QbMN QQ Qeh Qab QN Qat QbMS QaT QdJ Qkh Qa0 QE7.
Import Q36 Qwn QchC Q3t Qaa Qas QbMT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Definition Yipo {F}(s:state 64 F):=forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yb2 s bs tx/\Yb7 s tx/\ (forall spec,List.In spec tx_rows ->Ygy s tx spec).
Theorem Yipp {F}(s t:state 64 F)bo saved ret:mapped s ->Yipj s bo ->Yipo s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Y8a bo saved s ->Y8a bo saved t.
Proof.
intros M(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer)Fields Run(Group&Slot).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Fields bs tx Bs Ts)as(Reads&Floor&Links).
pose proof(Yipf s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+exact(YipV s t clear_storage _ log(proj1 M)eq_refl Run J).
+exact(proj1(Yft6 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold Yl;rewrite(Yipn s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q9r.
Module QchD.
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
Import alignment.
Import QZ QT Qage QQ Qaf Qaq QJ Q3t Qwn Qa5 QN SiteTracker Qak.
Import Q9r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Definition credit_live {F} bo(s:state 64 F):=YipW s bo/\Yipo s.
Definition Yipq {F}(s:state 64 F)bo:=forall site u args ps sh val last,lreach Yd4 s site u ->YN site(strlit "create_ether")args ->QJ.entry_call u(strlit "create_ether")args credit_body ps sh ->let entry:=set_locals ps(dec_clock u)in evaluate(credit_body,entry)=(Some(panSem.Return val),last) ->YipW entry bo ->Yipo u ->Y8a bo(Yl entry bo 32)last/\Yipo last.
Local Lemma Yipr:exists pars,FLOOKUP Yi(strlit "create_ether")=Some(pars,(credit_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem joint_return {F}(s:state 64 F)bo:mapped s ->Yipq s bo ->forall site u args body ps sh val last,lreach Yd4 s site u ->YN site(strlit "create_ether")args ->QJ.entry_call u(strlit "create_ether")args body ps sh ->evaluate(body,set_locals ps(dec_clock u))=(Some(panSem.Return val),last) ->credit_live bo u ->Y8a bo(Yl u bo 32)last/\Yipo last.
Proof.
intros M Leaves site u args body ps sh val last Visit Here Enter Run(Group&Fields).
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof Enter as(xs&_&L&_).
destruct Yipr as(pars&Fn).
pose proof(Yak u _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Fn L)as ->.
set(entry:=set_locals ps(dec_clock u))in*.
pose proof(YipX u entry bo eq_refl eq_refl eq_refl Group)as Initial.
exact(Leaves site u args ps sh val last Visit Here Enter Run Initial Fields).
Qed.
End QchD.
Module QchE.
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
Import option.
Import asm.
Import QaD QZ Qag QU QHG Qafd QaW QafP QgD QbXO Qa7 QafQ QaYr Qbg QaX QaGI QbXJ Qef QeL Qaf QaZ6 QJ QY QN Qb1m QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yips input ctxt s0 k before st raw q t bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yo6 before ->reached QG.entry_call start Ybxs st ->Ya st(strlit "raw")raw ->reached Yo6 before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0060.Qafd.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad At)as(p&h2&Mark&To2&Path).
pose proof(Yc3 Ycws _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_&_&Names&_).
rewrite(proj2(Yai _ _ Names _ _ _ _ Ch(eq_refl:keeps_key(strlit "bs")Ydx Yyn=true) (reached_trans _ _ _ _ _ _ Path To)))in Name.
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C To2)as(u&Site&Route).
destruct(Yehc input ctxt s0 k u D Site)as(si&pl&block&Si0&O&P&B&Fl0&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data u h2 pl arr n(YJ _ _ C _ _ Site)P Arr Count ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
destruct(YcwO input ctxt s0 k u D Site)as(i&payload&fin&b&_&Si1&Pl1&_&_&Room&Gap&_&_&Bg&Limit).
unfold Ya in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as<-;rewrite P in Pl1;injection Pl1 as<-.
rewrite G,Bg in Name;injection Name as<-.
assert(Si:Ya h2(strlit "si")si)by(unfold Ya;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YgNF start st C Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdQf start en3 C En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgNk start h3 h2 C To3 To2)as ->.
destruct(Yoy h2 _ _ _ _ _ _ _ _[ValWord si] (YJ _ _ C _ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold Yl in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgNl input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End QchE.
Module QRO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QaW QJ Q3s Qa5 QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition Yipt:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition Yipu name:exp 64:=panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:collect_sites YipZ Yd4= [YipY[sender_operand;Yipu "gra"];YipY[Yipt;Yipu "tf"]].
Proof. vm_compute;reflexivity. Qed.
Lemma Yipv {F}(s:state 64 F)e amt ps sh(P:word 64->Prop):code s=Yi ->QJ.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh -> (forall key,eval s e=Some(ValWord key) ->P key) ->exists key,Ya(set_locals ps(dec_clock s))(strlit "addr")key/\P key.
Proof.
intros C(vs&Args&L&_)Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl(Provide key eq_refl)).
Qed.
End QRO.
Module QS3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QbEk QaW QJ Q3s Qa5 QN SiteTracker.
Import QRO QlS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import List.
Import ListNotations.
Import extra.
Local Definition sender_site:=YipY[sender_operand;Yipu "gra"].
Local Definition Yipw(p:prog 64):bool:=match p with|Seq _(Seq(Call _ f(Var Local k::_))_)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender") |_=>false end.
Local Example sender_order:collect_sites Yipw Yd4=[].
Proof. vm_compute;reflexivity. Qed.
Lemma Ygde {F}(s v:state 64 F)args next rest:lreach Yd4 s(Seq(YipY args)(Seq(YipY next)rest))v ->sender_site<>YipY next.
Proof.
intros Site Eq;unfold sender_site,YipY in Eq;injection Eq as<-.
pose proof(QbEk.selected_lexical_site _ _ _ _ _ Site(eq_refl:Yipw(Seq(YipY args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.
Definition credit_address {F}(s:state 64 F)(key:word 64):=forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n key+27<=w2n bs+80 \/exists msg fence first,YhQ s bs tx msg fence first key.
End QS3.
Module QFM.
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
Import QZ QFA QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q2L.
Definition Yipx {F}(start:state 64 F)lower:=YhqP start lower/\ YewB start lower.
Definition Yipy {F}(en u:state 64 F):=forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->Yl u env 32=Yl en env 32.
End QFM.
Module QzG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaX QbH QQ QTn Qbv Qaf QJ QcHW QFM QahV Qa5 QY QN QG QTW Qak Qiz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import List.
Import ListNotations.
Local Example settled_scope:route_root_checks[binding_tail](Yaez "used_before_refund")Yaf=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yipz {F}(start en site:state 64 F)bo arr pl rows n bs ws:=Ylu bo arr pl rows n bs(fun c=>c=ws)site/\ YhnR start site bo arr pl rows n bs ws/\ YkB site bs bo/\Yipy en site.
Lemma Yiq0 {F}(start en s:state 64 F)lower:mapped start ->reached QG.entry_call start Yaf en ->reached Yaf en Yd4 s ->lower<=clock s ->exists site ls ret val,reached Yaf en YcQ site/\lower+1<=clock site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\ lower<=clock ret/\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(YdXe _ _ _ _ _ _ _ _ settled_output_route settled_scope(proj1 M)R Site)as(c&At&q&u& [= <-] &Edge&_& <-).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R At))as C.
destruct(Yl0 _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc&ls&rt&val&z&Entry&Returned& ->).
pose proof Entry as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End QzG.
Module QchF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import ffi.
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
Import ListNotations.
Import QaP QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
End QchF.
Module Q7v.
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
Import QdW Qb8 QZ QT QdG Qc3c QJ Qab Qre QN QG Qc31 Qc39 QbV QcHy QTs QeW.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yiq1(start:state 64 HostMemory.HostMemory)lower bo:=forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u)in((call=YjV/\reached QG.entry_call start YaO u) \/ (call=YgI/\ exists b z,reached QG.entry_call start YaO b/\ evaluate(YjV,b)=(None,z) /\reached Ylt b Yju u/\ Yj u=Yj z/\clock u<=clock z)) ->call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->Yx1 args u sys ->reached QG.entry_call start call u ->reached call u body sys ->Yj sys=Yj u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YOO start sys lower(bo+n2w 32)%w/\ forall v w,reached body sys YeJ v ->evaluate(Yba,v)=(None,w) ->Yl w bo 32=Yl v bo 32.
End Q7v.
Module QchG.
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
Import QRA Qcx Qcb Qe3 QZ Qag QU QIm Q8c Qan Qbo Qah QbCu QaE Qd1 QaM QQ QcY Qd2 QIE Q55 QUb Qb33 QVw QVb QJC Qai QoN Qaf QJ QbX QTS QL9 QcXk Qcgs QY QN Qat Qgu QG Qay Qae Qak.
Open Scope N_scope.
Local Definition edit_cut:=before_mark Ye0 Yqg.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma Yiq2:List.forallb(Qag.entry_ok(strlit "ws")edit_member)(functions guestAst)=true/\ keeps_key(strlit "ws")edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Lemma Yiq3 {F}(e site:state 64 F):code e=Yi ->caller_path Ye0 Yen site Yqg e ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfM _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yap _ _(proj1 Yiq2)(edit_cut,e)C(proj2 Yiq2)_ t Run).
Qed.
Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let base:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yip2 start lower ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->Yil tx storage s ->YeG tx log s -> (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya6 start world) ->admission_cache s bs pl rows n bo arr tx log buf ->admission_cache e bs pl rows n bo arr tx log buf/\YeG tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above LowJ EndJ Edits Layout Scan Root Links Work(world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &nib&K&Nib).
assert(Digits:Yif start world).
{ intros w Hw;unfold Yn in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig. }
set(regions:=Yiav bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> &_)|(Seg&_)]];try lia.
pose proof(Yt3 _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price Site)))as Cs.
destruct(Yiou input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above ltac:(intros en w At W NB b len O;rewrite(Ykt input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcJ start))YaG=Some(ValWord w))in W;rewrite K in W;injection W as<-;specialize(Cover b len O);lia)ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(YfJj input ctxt s0 k u v world rv D Digits(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YC in InX;lia)ltac:(lia)EndJ ltac:(intros balance u v r R JU Arg((Active&Ext&Apart) &Su&Ru)Run Time LogEnd Words;refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU _ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd); [intros en w At W NB b len[[_ Hi]|[-> ->]];lia|split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]]) (conj(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)as((Le&_) &Result&Keep).
split;[|exact Result].
destruct(YAD _ _ _ _ _ Path)as(last&Run&Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia)Cache Place Gap(Yiq3 s e Cs Path)_ _ Le Keep).
- rewrite<-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite<-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End QchG.
Module QchH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD QfJ QcQE Qbw Qcb QjP Qe3 QT QU QcFH Qan Qbj Qah QSQ QaM QQ QIE Q8l Q55 QUb Qb2n QJC Qac Qai QJ QaV Qab QcXl Qfn QY QN Qb2q QG Qay Qak Qba Qx8 Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Local Abbreviation mark:=(Yfv "sender").
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 s tx h ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yaw s ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YEg next tx key/\ YcK bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next/\ (w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.QcQE.YelE as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite ProofBatch0124.QcQE.Ye8N in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yel9 en tx h).
{ apply(YelA s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhka input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Ycc seen en eq_refl).
exact(YIp s seen Data(YbJ _ _ _ _ Seen) (Qbj.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiIk input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Ycc mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data(YbJ _ _ _ _ Seen)(Qbj.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions D U P Out(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QchH.
Module QchI.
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
Import QhV QxR Qcb Qe3 QqP QT Qag Q8c QbCu QQ Qd2 QIE Qb2o Qb2z Q55 QUb Qun QoN Qaf QJ QcXk QcXl QY QN Qat Qgu QG Qay Qae.
Open Scope N_scope.
Local Definition suffix_cut:=Qb2o.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma Yiq4:List.forallb(Qag.entry_ok(strlit "ws")suffix_member)(functions guestAst)=true/\ keeps_key(strlit "ws")suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let base:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out suffix_cut s ->w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run(Work&world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &_).
assert(Digits:Yif start world).
{ intros w Hw;unfold Yn in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig. }
set(regions:=Yiav bs world item base).
set(saved:=Yiav bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YC b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcK bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) -> (forall b len a,regions b len ->YC b len a -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(Yo1 input ctxt s0 k out _ u D Out Here)as(block&Name&Key).
destruct L as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Ywd input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_&Later)]];[contradiction| |];unfold YC in W;lia. }
assert(Price:forall u v r,reached suffix_cut s YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) ->YcK bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(YfJj input ctxt s0 k u v world r D Digits(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_&_&_&Room&Ready).
destruct R as[Bad|[(-> &_)|(Seg&_)]];[contradiction|unfold YC in W;lia|].
pose proof(Yt3 _ _ _ Ready _ _ Seg);unfold YC in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply QhV.active_key_region|exact H])ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run(conj(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout) (conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active&Ext&Apart) &_&Keep).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yap _ _(proj1 Yiq4)(suffix_cut,s)Cs(proj2 Yiq4)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Low Log Cache Place Gap Gl Dom Byte _(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End QchI.
Module QchJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QcgW Qcb Qkp Qe3 QT QU QIm Qan QaJ QaM QIE Qb30 Q55 QUb Qb2n QJC Qai Qaf QJ Qab QchH QcXl QchI QY QN QG QRK Qay Qak Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Local Abbreviation mark:=(Yfv "sender").
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 p tx h ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,child_run Yf4 p YtI bound/\caller_path Ye0 Yen e YtI bound/\ Yaw bound/\ (w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YRu Ye0 Yen e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaew YtI eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb30.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb30.Yele p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Ycc p en eq_refl Links))as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live&FirstCache).
pose proof Empty as(_&Htx&_).
destruct(YioS input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[exact(Ycc last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yj z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End QchJ.
Module QchK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD QfJ QcQE Qbw Qcb Qkp QU6 Qe3 QZ QT QU Qdj QIm Qan Qbj Qah QaJ QaM QQ QIE Qb32 Q8l Q55 QUb Qb33 QVw QxO QJC Qac Qai QJ QcXl QY QN QG QRK Qay Qak Qx8 Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import extra.
Local Abbreviation mark:=(Yfv "acct").
Definition second_account_site:=match first_before mark Ye0 YtI with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\ (w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf) /\ (forall storage,w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb33.shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YIp p s Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce(Ycc s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Ycc z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QchK.
Module QchL.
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
Import Qcq Qcgb QcHs QgF Qcb Qez Qas Qkp Qag QU Qaw QIm QcFC QaW Qah QaJ Qa7 Qbg QaM QQ Q8N QcFD Q55 QUb QcEh Qb2n Qun Qai QcFJ Qoy Qaf Qc4 QJ QL9 Qcgr QchG Qcgs QcXl QchJ QchK QY QN QbXr QG Qak Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->Yaw p ->Yip2 start lower -> (forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf) ->exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\ located_cache start e bs pl rows n bo arr tx log buf/\YeG tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YelD input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)as(bound&Edge0&_&Links&PriceCache).
assert(E:bound0=bound)by exact(YioX p bound0 bound(YJ _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupCache&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal. }
destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Ywd input ctxt s0 k out _ q bs scratch D Ro(reached_trans _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(Yip1 pre m q bs tx log PreCode Fresh(reached_trans _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work&Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)as(Result&Live).
exists tx,log,buf;split.
- destruct Result as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&_&Te&_) &_);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite<- (Yiq3 q e(YJ _ _(YJ _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End QchL.
Module QchM.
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
Import HostMemory.
Import QcD Qbnm Qas QIm Q8c Qan QaM QoN QJ Qa5 QN Qat Qau Qae.
Open Scope N_scope.
Import QTS QeJ QR4 QpL QaP Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiq5(start e site:S)bs arr:code e=Yi ->caller_path YnP YcQ site Yen e -> (forall prop,YuN e bs prop ->YuN site bs prop) ->YemM e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->YdS start e bs arr ->YdS start site bs arr.
Proof.
intros Code Tail Rows((h&top&H&Ptr&Grow) &_&Dom&Byte&_)Keep(hp&world&item&P&Work&Cache&Place&Gap).
unfold Yn in P;rewrite H in P;injection P as<-.
pose proof Work as(Low&_).
pose proof(YlI e h world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
specialize Keep with(h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(YiZ e site h top world item Cache(proj1 Grow) (Yiat e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_&_&B).
apply(Keep a H);unfold YC in Cell;[|lia].
destruct Seg as[(-> &_)|Sg];[lia|].
destruct Cache as(_&_&_&Room&Ready).
pose proof(Yt3 _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.
Import Qhf.
End QchM.
Module QzM.
Import Qac.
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
Import QcHs Qkp QT Qaw QIm Qah QaJ QaM QQ Qai Qoy Qaf Qc4 QJ QG QJb.
Open Scope N_scope.
Import QcXl QchL QTS Qch0 Qch4 QcgR Qg2 Qas.
Import Q3A QvE QeJ QcD Qau QcA QvC QcXQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yiq6(start e:S)bs pl rows n bo arr tx log buf:located_cache start e bs pl rows n bo arr tx log buf ->YdS start e bs arr.
Proof.
intros(Work&world&item&Low&Cache&Place&Gap& (hp&old&fresh&H&_&_&_&Fit&_&_&Block&Tx&_&Group&_) &_&Apart).
exists hp,world,item;refine(conj H(conj(Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(YiZ e e tx hp world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(Yvu e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r(in_or_app _ _ _(or_introl In))b len c k(or_intror Seg)Sg).
Qed.
Theorem Yiq7 input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->YcO pre bs ->YdS start pre bs arr ->YdS start e bs arr/\ exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\ admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof Path as(Root&Fresh&Route&Cut&_&_&_&_&_& (cell&InC) &_& (_&Cats) &_).
assert(At:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YS7 _ _ start pre lower ProofBatch0128.QcXQ.transaction_output_observer M Base U P Root Time)as(other&init&Bo&Init&Ptr0&To).
pose proof(YhqV start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(YioJ input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)as(p&Head&Tail&Tp&Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To(Cats cell InC)J Cache)Active)Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live(YipK input ctxt s0 k lower D U P YipQ)Price)as(tx&log&buf&Ts&J&Located&_).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(Yiq6 start e bs pl rows n bo arr tx log buf Located).
Qed.
Import QchM QRp QpL QRK QawU Qa5.
Definition Yiq8(start:S)lower:=forall pre m env first bs pl rows n bo arr ws cells,Y7a start pre m env first lower bs pl rows n bo arr ws cells ->YcO pre bs.
Definition YIl(start site:S)lower bs:=exists e pl rows n bo arr tx log buf,Y03 start site e lower/\ FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\ FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\ admission_cache e bs pl rows n bo arr tx log buf.
Definition Yiq9(start en site:S)lower bs arr:= (exists e,YCZ start site e lower) /\ (Yiq8 start lower ->YdS start en bs arr ->YdS start site bs arr/\YIl start site lower bs).
Theorem YiqA input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start en m e first lower bs pl rows n bo arr ws cells ->caller_path YnP YcQ site(Ydn false)m ->Y03 start site e lower -> (forall prop,YuN e bs prop ->YuN site bs prop) ->Yiq9 start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(Yiq7 input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells D U P Index(Links en m e first bs pl rows n bo arr ws cells Index)Cache)as(Ready&tx&log&buf&Ts&J&Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_&_&_&_&_&_&_&_& (_&_&_&_&Keys) &_).
rewrite(Keys(strlit "ts")(or_introl eq_refl)), (Keys(strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R&Fresh&PathE&_).
assert(First:first_before Ye0 YnP(Ydn false)=Some Yen)by(vm_compute;reflexivity).
destruct(Yw0 Ye0 YnP _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(Y07 _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_&_&_&_&_&_&_&_&Frame&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Fresh(path_mapped _ _ _ _ M R))as Mm.
exact(Yiq5 start e site bs arr(YJ _ _(proj1 Mm)_ _(cut_path_reaches _ _ _ _ _ PathE))Tail Rows Frame Keep Ready).
Qed.
End QzM.
Module QchN.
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
Import words.
Import asm.
Import alignment.
Import Qac QcGM QY Qaa Qdy Q7Q Q4l Qvj QbXm QgF Qag QZ Qb8 QbY Qkp QU Qcc Qaw QIm Qp9 QlD Qan QcGf QcFZ Qah QaJ Q2a QQK QcGW QaM QQ QcFD Qpj Qai Qoy Qc4 QJ QXx Qa5 QN QG Qay Qae Qak Qiz Qb3I QcF9 QcF8 QHz Qad Q1R Qlu QAo.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QzG QcHo QTW QzM.
Theorem YiqB input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) ->forall en sc,reached QG.entry_call start Yaf en ->reached Yaf en YcQ sc ->lower<=clock sc ->Yiq9 start en sc lower bs arr/\ (88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->YkB en bs bo ->Yipz start en sc bo arr pl rows n bs ws) /\ inv sc/\YPd start sc bo arr pl rows n bs ws bo/\ (FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->w2n(YD bs)+52<=w2n bo ->Yl sc bo 32=Yl en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->YhkN e bs pl rows n bo arr bo/\YVo e/\Yg3d e bs/\YhkP e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(YhnS input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Ren))Visit eq_refl)as Way.
rewrite Yh83 in Way.
destruct(Y3f _ _ _ _ _ _ Way Yh84)as(mid&Fresh&Route).
pose proof(Yh82 YP9 YnP _ _ _ _ Route Yh85 Yh87)as Path.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yevm start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUr start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(_&InvSite&_&e&PathE&TimeE&FrameE&_&Older&RowFrame&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split.
{ destruct(Yn4 input ctxt s0 k b lower D U P TimeB Beacon)as(other&hdr&block&count&_&_&Sp&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(YeiS start en mid lower bs pl rows n bo arr ws M B U P ltac:(lia)Fsite Fresh(proj2 Ien ws eq_refl)Rows)as(Keep&Gap).
refine(YiqA input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp(conj(ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj(eq_trans Keep Word)Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _(conj FrameE Older))))))).
exact(YiaY input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien(eq_trans Keep Word)Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(YhqN input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)as(GapE&Interval&env&hp&KeepE&Floor&Fit&Hp&_&Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat(YD bs)ltac:(lia)ltac:(lia) (conj(YhkO e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _(reached_root _ _)))in Named;injection Named as<-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(Yhn9 input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_&_&Kept&_).
assert(Re:reached Yaf en Yen e).
{ rewrite Yh83;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YdIu _ _ start e lower environment_after_block M B U P(reached_trans _ _ _ _ _ _ Ren Re)TimeE)as(out&hp&NameE&Hp&Front&Floor).
rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Men) (eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)Re)),Bo in NameE;injection NameE as<-.
pose proof Receipt as(pub&rcs&count&_&_&_&_&Rcs&End&_).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yl;rewrite(Older hp(bo+n2w 32)%w Hp ltac:(lia)ltac:(lia));apply Kept;lia.
Qed.
End QchN.
Module Q2i.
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
Import Qcc Qq7 QUG Qvs Qrg Qme QbY QZ Qae Qaa QN QT QJ QeV QeB QdB Qab QdG QeW QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qq7 Qbl QbO QcA Qau QbC Qat QaP.
Import Qcy Qg2 Qlc Qa8 Qfk QaT.
Import lemmas.
Lemma YiqC {F}(s t:state 64 F)bs pl rows n bo arr c hp top:YbT s bo arr pl rows n bs c ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YZn s t hp bs ->YcO s bs ->YcO t bs.
Proof.
intros((_&PlLo&PlEnd&_) &_&Ix&_)H T Grow Dom Byte Keep(h1&item&P& (D&Cell) &R&W).
destruct Ix as(h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yn in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as<-;injection P as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Bind In)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(Ya9 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yl in*;rewrite Keep;[exact Cell| | |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrw t hp top q Grow);apply(YeU s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof(Ydo s hp q b len Fresh Seg)as(Lower&Roof).
pose proof(Apart bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as A.
pose proof(proj1 Fresh);unfold YU in A;unfold sourceBase in*;apply Keep;lia.
Qed.
End Q2i.
Module QchO.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpL Qcc Qau QJ Qaf QG QQ Qac QY Qai QbY Qab Qiz Qxa.
Open Scope N_scope.
Import QwO Qre Qc4 QCt Qme QeE QaX Qk7 Qxa QG QaJ.
Import Qb8 QdW.
Import finite_map.
Import QdG QoW QcZ QR3 QcHv Qb8 QeW QSO Qkp QaM.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
  Theorem YiqD(start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(Q:state 64 HostMemory.HostMemory->Prop):let J:=fun s=>mapped s/\YbT s bo arr pl rows n bs ws/\Q s in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall u v,Yj v=Yj u ->Q u ->Q v) -> (forall u v,reached QG.entry_call start Qc4.fresh_tx_call u ->lower<=clock u ->evaluate(Qc4.fresh_tx_call,u)=(None,v) ->YbT u bo arr pl rows n bs ws ->Q u ->Q v) -> (forall u v,mapped u ->evaluate(YrC,u)=(None,v) ->YbT u bo arr pl rows n bs ws ->Q u ->Q v) ->reached QG.entry_call start YaO b ->J b -> (forall bret,evaluate(YjV,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) -> (forall h hret,reached Ylt b Yju h -> (exists z,evaluate(YjV,b)=(None,z) /\clock h<=clock z/\Yj h=Yj z) ->evaluate(YgI,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->reached QG.entry_call start(Seq Yet YfC)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,Yj v=Yj u ->J u ->J v).
{ intros u v E(Mu&C&G);split;[change(mapped(Yj v));now rewrite E|split].
- exact(Yyf u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(YLq start initial M Site)as(b0&At&Path).
assert(E0:b0=b)by(exact(Yfo start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(YtA _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YlA(Seq Yet YfC)initial(Seq YjV Yon)b)in Way.
destruct(YwL YlA _ initial b YjV Yon eq_refl Way)as(bret&Beacon&NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YlA _ initial bret(strlit "lasth")One Ycts(Seq YCp Yju)eq_refl NextB)as(val&Arg&Valid&More).
destruct(YwL YlA _ initial _ YCp Yju eq_refl More)as(h&Hash&History).
change(caller_path YlA(Seq Yet YfC)initial(Seq YgI YhV)h)in History.
destruct(YwL YlA _ initial h YgI YhV eq_refl History)as(hret&Run&Tail).
assert(Rb:reached Ylt b Yon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached Ylt b Yju h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached Ylt b YhV hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yj h=Yj(set_var(strlit "lasth")val bret)).
{ exact(YCa(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh(ex_intro _ bret(conj Beacon(conj(ltac:(lia):clock h<=clock bret)SF)))Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yhqd _ b initial _ _ _ J Same _ Tail history_tail_checked(YJ _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Yevv p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu&C&G);split;[exact(YI _ _ _ _ Run1 Mu)|split].
+exact(YeAO start u v lower bo arr pl rows n bs ws M B U P ltac:(lia)Visit Run1 C).
+exact(Fresh u v Visit ltac:(lia)Run1 C G).
- destruct Old as(Mu&C&G);split;[exact(YI _ _ _ _ Run1 Mu)|split].
+exact(YeYN u v bo arr pl rows n bs ws Mu Run1 C).
+exact(Anc u v Mu Run1 C G).
Qed.
End QchO.
Module QN7.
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
Import lemmas.
Import alignment.
Import QJZ Qb8 QT Qcc Qai QJ QeJ QY QN QG Qk7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiqE input ctxt s0 k b sys lower bs arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YdS start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D(reached_trans _ _ _ _ _ _ At Site)Time U P)as(b0&hp&world&base&bo&item&At0&_&H&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(Yfo start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite B in Name;injection Name as<-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.
Lemma YiqF {F}(s:state 64 F)bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:YbT s bo arr pl rows n bs c ->YbT s bo0 arr0 pl0 rows0 n0 bs0 c0 ->bs=bs0/\arr=arr0.
Proof.
intros((B&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (O&_&_&Fields) &_) &_) ((B0&_) & (idx0&h0&key0&log0&hdr0&tab0&_&_&_&_&_&_&_&_& (O0&_&_&Fields0) &_) &_).
rewrite B in B0;injection B0 as<-;rewrite O in O0;injection O0 as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&_&A).
destruct(Fields0 56 arr0(or_introl eq_refl))as(_&_&A0).
rewrite A in A0;injection A0 as<-;auto.
Qed.
End QN7.
Module QchP.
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
Import lemmas.
Import alignment.
Import QcD QoA QbY QZ Qag Qcc QpL QSh Qmz Qav Qan QQ Qpj Qai Qaf QJ Qab QeJ QLq QN Qau QG Qoq Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiqG(start s t:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr c rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ym9 s ->evaluate(Ym9,s)=(Some(panSem.Return rv),t) ->YbT s bo arr pl rows n bs c ->YdS start s bs arr ->YdS start t bs arr.
Proof.
intros M B U P Cut At Run C(hp&world&item&Ptr&Work&Cache&Place&Gap).
pose proof C as((_&PlLo&PlEnd&_)&_&(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YeAI start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)as(top&Top&Grow&Limit&Older&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Work as(Low&_).
pose proof(YlI s h world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(YiZ s t h top world item Cache Grow _ Dom Byte _).
+exact(Yap(strlit "ws")Ynv(proj1 decoder_keeps_ws)(Ym9,s)(YJ _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a Reg[L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrK s t world bs lo hi(Yq item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(YeiT s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.
Definition YiqH(start first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws s:=Ygx first bo arr pl rows n bs ws s/\YdS start s bs arr.
Lemma YiqI(start first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws en:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->YiqH start first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YiqH start first bo arr pl rows n bs ws u ->YiqH start first bo arr pl rows n bs ws v) ->reached QG.entry_call start Yaf en ->lower<=clock en ->YiqH start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=YiqH start first bo arr pl rows n bs ws).
assert(Frame:forall u v,Yj v=Yj u ->I u ->I v).
{ intros u v E(G&Cache);split.
- exact(Yevl first bo arr pl rows n bs ws u v E G).
- change(YdS start(Yj v)bs arr);rewrite E;exact Cache. }
refine(YefB start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T((Mu& [Out Cat] &Word&Rows) &Cache).
split;[|exact(YiqG start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YeiX start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YeYO start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YeAM start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End QchP.
Module QchQ.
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
Import lemmas.
Import alignment.
Import QbY QT Qpj QJ QeJ QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiqJ(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=let guard:=Ygx b bo arr pl rows n bs ws in(forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower<=clock init ->guard init ->YdS start b bs arr ->YdS start init bs arr) /\ (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v ->YdS start u bs arr ->YdS start v bs arr).
End QchQ.
Module QchR.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QchO QdW Qb8 QdG QeW QQ Qpj Qai QJ Qab Qre QchQ QeJ Qs9 QG Qak.
Open Scope N_scope.
Import finite_map.
Import string.
Import mlstring.
Local Opaque evaluate guestAst.
Definition YiqK(b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=let guard:=Ygx b bo arr pl rows n bs ws in(forall z,evaluate(YjV,b)=(None,z) ->lower<=clock z ->guard z) /\ (forall h v,reached Ylt b Yju h -> (exists z,evaluate(YjV,b)=(None,z) /\clock h<=clock z/\Yj h=Yj z) ->evaluate(YgI,h)=(None,v) ->lower<=clock v ->guard h/\guard v).
Definition YiqL(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=let guard:=Ygx b bo arr pl rows n bs ws in let Q:=fun s=>YdS start s bs arr in(forall z,evaluate(YjV,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\ (forall h v,reached Ylt b Yju h -> (exists z,evaluate(YjV,b)=(None,z) /\clock h<=clock z/\Yj h=Yj z) ->evaluate(YgI,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\ (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v ->Q u ->Q v).
Theorem YiqM(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->w2n bs<=w2n arr ->Ygx b bo arr pl rows n bs ws b ->YiqK b lower bo arr pl rows n bs ws ->YiqL start b lower bo arr pl rows n bs ws ->YiqJ start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb(Beacon&Hist) (BeaconStep&HistoryStep&Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(YiqD start b initial lower bo arr pl rows n bs ws(fun s=>YdS start s bs arr)M B U P _ _ _ R(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First))_ _ Site Time))).
- intros u v E C;change(YdS start(Yj v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(YihC start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(YihB start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T(_&_&Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T(_&_&Cache).
destruct(Hist h v Rh Prior Run T)as(Gh&Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End QchR.
Module QchS.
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
Import QT QU Qan Qaa Qeb QQ Qai QJ Qab QaQ Qat QIo Qau QG Qc2n QaCr Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QbO.
Local Opaque evaluate guestAst.
Import Q0x Qa8 Qat Qau.
Import Qc8z.
Theorem YiqN(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YNq s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yus hp).
{ unfold Yus;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPy start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yn in PH;rewrite H in PH;injection PH as<-.
refine(YhZk s t hp top index H Top(proj1 Span)Ix Name Dom Byte(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
intros b len a P0 Cell.
pose proof(proj2(Ydo s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold YC in Cell;unfold YU in IndexGap.
apply Write;[lia|];intros ->;rewrite Yo in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QchS.
Module QchT.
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
Import QT QU Qan Qaa Qeb QQ Qai QJ Qab QaQ Qat QIo Qau QG Qc2n QaCr Qae Qa8.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import Q77 QlL QbO Qac Qel.
Local Opaque evaluate guestAst.
Theorem YiqO(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->forall bound,YdG s dir(YRI bound) ->YdG t dir(YRI bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yus hp).
{ unfold Yus;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPy start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yn in PH;rewrite H in PH;injection PH as<-.
refine(YiZm s t dir bound hp top parts records zones index Reads Dir Name Ix(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp/\YU b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(Yn1 _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Ydo s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YC in Cell;unfold YU in Space;apply Write;[lia|].
intros ->;rewrite Yo in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QchT.
Module QchU.
Import QchS Q3z QchT QZQ Qu8 Qc9M Q3P QqU Q73 Qfg Qcy QcA.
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
Import QcD QZ QT Qag QU Qan Qaa Qeb QQ Qai Qaf QJ Qab QeJ QaQ Qat QIo Qau QG Qoq Qc2n QaCr Qae Qa8 QcA Qct.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QbO Qac Qel Qb2.
Local Opaque evaluate guestAst.
Theorem YiqP(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YzH s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YdS start s bs arr -> (forall hp world item,Yn s hp ->Yb0 s hp world item ->forall b len,YV item b len ->~YC b len(packet+n2w 40)%w) ->YlB s dir ->YFS s bs ->Yhay s bs arr packet ->Yim4 t bs arr/\YlB t dir/\ ((forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->YFS t bs/\forall key,Yhas s bs arr packet key ->Yhat t bs arr key) /\ (forall key,(forall w q,Yaz s w q ->Yiv bs key q) ->forall h w q,Yn t h ->Yb0 t h w q ->Yiv bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart Seed Header Registry.
pose proof(YiqN start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yus hp).
{ unfold Yus;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPy start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YlI s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yo in Small by(pose proof(w2n_lt hp);lia);lia]. }
assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:Yb0 t top world item).
{ refine(YiZ s t hp top world item Cache(proj1 Span)_ Dom Byte _).
- exact(Yap _ _(proj1 decoder_keeps_ws)(YoK,s) (YJ _ _(proj1 M)_ _ Site)Yict _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YC in Cell;lia|].
apply Write;[unfold YC in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h&parts&records&zones&old&fresh&index&PH&Dir&_&_&_&_&_&Name&_&_&Ix&_&_&_&_&_&_&DirGap&IndexGap).
unfold Yn in PH;rewrite H in PH;injection PH as<-.
assert(LiveS:Yaz s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(Yim6 start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia)LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_&_&_&_& (_&Tab&_) &_).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as<-.
exact(YiqO start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _(World& (_&SlotQ) &_&_&Rq).
destruct After as(Wt& (_&St) &_&_&R).
rewrite Wt in World;injection World as<-.
assert(q=item).
{ refine(Ya9 t h top q item(YaQ _ _ _ Rq) (YaQ _ _ _ R)_);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:Yaz t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H(Yham start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia)EarlyIndex)MarkIx(Names _(or_intror(or_intror(or_introl eq_refl))))_ Dom Byte Write world item LiveS).
intros p Hp;unfold Yn in Hp,Top;rewrite Top in Hp;injection Hp as<-;exact(proj1 Span). }
refine(Yhan start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia)Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(Yib9 s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp/\YU b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(Yn1 _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Ydo s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YC in Cell;unfold YU in Space;apply Write;[lia|].
intros ->;rewrite Yo in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QchU.
Module QchV.
Import Q3z QZQ Qu8 Q3P Qt8 QqU QeD QcD Qct Qnq.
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
Import QcD QT QU QpL Qan Q5U QK4 QaY QQ Qai Qaf QJ QaV Qab QeJ QY Qat Qau QG QaCr QbV Qae Qa8 Qct.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QDz QchU QYg QlH QdB Qb2.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiqQ(start sys:S)bs arr:=exists before mark packet dir,reached body sys YeJ before/\ Ya before(strlit "out")packet/\evaluate(Yba,before)=(None,mark) /\ YdS start mark bs arr/\YlB mark dir/\YFS mark bs/\Yhay mark bs arr packet/\ (forall buf,FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->Yhas mark bs arr packet buf/\forall w q,Yaz mark w q ->Yiv bs buf q) /\ forall hp world item,Yn mark hp ->Yb0 mark hp world item ->forall b len,YV item b len ->~YC b len(packet+n2w 40)%w.
Theorem YiqR(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YNJ sys fin rv bs pl rows n bo arr cell ->YiqQ start sys bs arr ->YdS start fin bs arr/\Yim4 fin bs arr/\exists dir,YlB fin dir/\ ((forall buf tab,FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->FLOOKUP(globals fin)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->Yhau sys fin bs arr) /\ (forall buf,FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->forall hp w q,Yn fin hp ->Yb0 fin hp w q ->Yiv bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&dir&Ru&Out&Ev&Cache&Layout&Header&Registry&Order&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YDX sys u before(YJ _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoK mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yig _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_&_&_&_&_& (_&A&_) &_) &_).
destruct Safe as(_&_&_&_&_&_&_&_& (_&B&_) &_).
rewrite A in B;now injection B. }
subst dir.
split.
- change(YdS start(Yj fin)bs arr);rewrite RetFrame.
exact(Yicv start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M Base U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Cache Apart).
- destruct(YiqP start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M Base U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Cache Apart Layout Header Registry)as(Saved&End&Storage&Key).
split;[exact(Yim5 last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(YhbB last fin directory RetFrame End)|split].
{ intros Bound;apply(Yhaw last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(Yag true)=Some(ValWord ix) ->w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
destruct(Storage Low)as(Stored&Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(Yn(Yj fin)hp ->Yb0(Yj fin)hp w q ->Yiv bs key q).
rewrite RetFrame;exact(Key key(proj2(Order key Name))hp w q).
Qed.
End QchV.
Module QUT.
Import Q3z QZQ QqU QeD Qct Qae.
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
Import QdW Qb8 QT QdG Qan QeW QK4 QQ Qpj Qai Qaf QJ Qab Qre QeJ QDz QchR QY QN QG QTs QcHy QcI2 QTW Qak.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition history_cache_origin(b u:state 64 HostMemory.HostMemory)args:= (reached Ylt b Yju u/\ YgI=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args/\ exists z,evaluate(YjV,b)=(None,z) /\clock u<=clock z/\Yj u=Yj z).
Definition YiqS(b u:state 64 HostMemory.HostMemory)args:= (u=b/\args=Yk7) \/history_cache_origin b u args.
Definition YiqT(origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list(exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=let guard:=Ygx b bo arr pl rows n bs ws in(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u)in origin b u args ->Yx1 args u sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->guard sys ->guard fin ->YNJ sys fin rv bs pl rows n bo arr ws ->YdS start sys bs arr ->Yicw start sys bs arr) /\ (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v ->YdS start u bs arr ->YdS start v bs arr).
Definition YiqU:=YiqT YiqS.
Import Q27.
Definition YiqV(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:=YiqT(fun b u args=>history_cache_origin b u args/\Yinv u bs arr)start b lower bo arr pl rows n bs ws.
Import QcCj Qag Qbns Qoq QaCr QbV.
Import QchV QbX.
Lemma YiqW(start sys:state 64 HostMemory.HostMemory)bs arr:code sys=Yi ->YhgU start sys bs arr ->YdS start sys bs arr ->YiqQ start sys bs arr.
Proof.
intros M(before&mark&packet&At&Packet&Inc&Cache) (_&world&item&_&Work& (Name&_) &_).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->Ya6 start ws).
{
assert(Visit:reached body sys YoK mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as<-;exact Work. }
destruct(Cache Workspace)as((CacheAt&Gap) &dir&Layout&Header&Registry&Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.
Lemma YiqX(start sys:state 64 HostMemory.HostMemory)bs arr:code sys=Yi ->YhgU start sys bs arr ->YdS start sys bs arr ->Yicw start sys bs arr.
Proof.
intros M Mark Cache.
destruct(YiqW start sys bs arr M Mark Cache)as(before&mark&packet&dir&At&Packet&Inc&Cached&_&_&_&_&Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.
  Lemma YiqY(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->w2n YG<=w2n bs ->YdS start b bs arr -> (forall ls rv z,let sys:=set_locals ls(dec_clock b)in Yx1 Yk7 b sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhgU start sys bs arr/\YNJ sys z rv bs pl rows n bo arr ws) ->forall u args,history_cache_origin b u args ->lower<=clock u ->Yinv u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args(_&_&z&Run&Time&Frame)Cut.
destruct beacon_call_shape as(Sb&Ab).
assert(At:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(Y14 b z Yk7(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site At))Run)as(ls&rv&fin&Done& -> &Reach&Ent).
set(sys:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark&Join).
destruct(YiqR start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join(YiqW start sys bs arr(YJ _ _(proj1 M)_ _ Root)Mark Cache))as(_&Saved&dir&Layout&Header&Order).
split;[exact(Yim5 fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)Ybv=FLOOKUP(globals sys)Ybv).
{ exact(Yap _ _(proj1 builder_key_checks)(body,sys) (YJ _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Done). }
exists dir;split;[exact(YhbB fin u dir Frame Layout)|split].
{ intros Bound;refine(Yhaw fin u sys u bs arr Frame _ _).
- rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(Yn(Yj u)hp ->Yb0(Yj u)hp w q ->Yiv bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite<-Key,<- (f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.
Lemma YiqZ(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:code start=Yi -> (forall ls rv z,let sys:=set_locals ls(dec_clock b)in Yx1 Yk7 b sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->YhgU start sys bs arr) -> (forall u args,history_cache_origin b u args ->lower<=clock u ->Yinv u bs arr) ->YiqV start b lower bo arr pl rows n bs ws ->YiqU start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout(Later&Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(YiqX start sys bs arr(YJ _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin(conj History(Layout u args History ltac:(lia)))Entry Root Run Time G G' Joined).
Qed.
Theorem Yiqa(start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->YiqU start b lower bo arr pl rows n bs ws ->YiqS b u args ->reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->Ygx b bo arr pl rows n bs ws u ->Ygx b bo arr pl rows n bs ws v ->YkB u bs bo ->memory u x=memory b x ->Yhqu start lower bo arr pl rows n bs ws x b u args ->YdS start u bs arr ->YdS start v bs arr.
Proof.
intros M Base U P Sponge(Steps&_)Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(Y14 u v args(YJ _ _(proj1 M)_ _ Site)Run)as(ls&rv&fin&Done& -> &Reach&Ent).
set(sys:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
pose proof(Yevl b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(Yevl b bo arr pl rows n bs ws(set_locals(locals u)fin)fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_&Join&_).
change(YdS start(Yj u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(YdS start(Yj fin)bs arr).
exact(Yicx start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.
Theorem Yiqb(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->reached QG.entry_call start YaO b ->YkB b bs bo ->Yhqu start lower bo arr pl rows n bs ws x b b Yk7 ->YgI=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs -> (forall h,reached Ylt b Yju h ->Yhqu start lower bo arr pl rows n bs ws x b h hargs) -> (forall z,evaluate(YjV,b)=(None,z) ->lower<=clock z ->YkB z bs bo/\memory z x=memory b x) ->YiqU start b lower bo arr pl rows n bs ws ->YiqL start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb&Ab).
assert(At:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(Yiqa start b b z lower bo arr pl rows n bs ws x Yk7 M Base U P Sponge Steps(or_introl(conj eq_refl eq_refl))(reached_trans _ _ _ _ _ _ R At)Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z&Bz&Tz&Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez&Wz).
assert(Eh:YkB h bs bo)by(change(YkB(Yj h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(Yj h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(Yiqa start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps(or_intror(conj Rh(conj Ah Prior)))(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R Rh)At)Run Tv Gh Gv Eh Wh(Hist h Rh)).
Qed.
End QUT.
Module QSq.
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
Import QT Qan Qah QaE QaM QQ Qai QJ QL9 QG Qco QJb.
Open Scope N_scope.
Import QRp QzM Q1R QJb.
Definition YHo(site:state 64 HostMemory.HostMemory):=forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log site.
Theorem Yiqc input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yiq8 start lower ->(exists e,YCZ start site e lower) ->Yaw site ->YHo site.
Proof.
intros D start U P Index(e&Via&pre&mid&first&b&pl&rs&n&bo&arr&ws&cells&Path)SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YipS input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(Yiai start site e lower tx log M Via Low Before _).
destruct Via as(_pre&_mid&_&_&_&_&_&Heap&Frame&Older).
destruct(YiaZ e site bs tx Frame Heap Older ltac:(lia)Bs Ts SiteLinks)as(Fields&Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_&_&_&_&WarmKeys).
rewrite<-(WarmKeys(strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_&_&_&_&WarmKeys).
rewrite<-(WarmKeys(strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End QSq.
Module QYB.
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
Import QST Qdl QaK QN QlS Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import alignment.
Theorem Yiqd {F}(s:state 64 F)bs tx msg fence first fence' first' left key:YaW s bs tx msg fence first left ->YhQ s bs tx msg fence' first' key ->YaW s bs tx msg fence first(fun b len=>left b len \/(b=key/\len=24)).
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Active&Unique&Bounds) (_&right& (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds') &Own).
pose proof(Y6H s h _ _ Active)as Group.
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywq s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywq s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Ywq s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size[L|[-> ->]]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End QYB.
Module QX8.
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
Import Qas QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yiqe(base:word 64->N->Prop)(key b:word 64)n:=base b n \/ (b=key/\n=24).
End QX8.
Module QX9.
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
Import QaC Qas QZ QU Qdv QlD QRV QOF Qnh Qbv Qxa QSa QS2 QJ Qhj Qj5 Qdl Qa5 QN QG Qay Qiz QHq Qww.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QX8.
Import alignment.
Definition Yiqf {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64) (sc:state 64 F) (sc_ls:fmap mlstring(panSem.v 64)) (result:state 64 F) (value:panSem.v 64) (obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in forall key msg ptr tx log buf dir floor fence first,let entry:=set_locals ls(dec_clock site)in let owns:=Yiqe(YNh(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YD bs)arr)key in Ya site(strlit "sender")key ->Yl site msg 16=Word key ->aligned 3 key ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->YbF site log/\YbX bs tx log bo arr floor ->YaW entry bs tx msg fence first owns ->Yeia site bs tx fence ->storage_before site tx fence ->YhnO site bs bo ->Yfnb site bs pl rows n bo arr tx log buf ws dir floor fence ->YN6 site msg fence first ->QOF.YNM site bs tx msg fence first ->(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) -> ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) -> (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->obligation entry ptr msg tx log buf dir floor fence first owns(YhqL site).
Import Q4Z.
End QX9.
Module QchW.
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
Import Qas QlD Qxa QJ Qj5 QN Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import HostMemory.
Import QX9 QeJ QzM Qra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yiqg(start:S)lower bo arr pl rows n bs ws site ls ret val:=Yiqf start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yn0 site bs pl rows n bo arr tx log buf msg fence first ->YdS start entry bs arr ->YdS start ret bs arr).
End QchW.
Module QchX.
Import QY.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM QbV Qai QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qhl Qbv Qak QgF Qgn Qd8 Qa6 Qgv QdV QaX Qc7 Qfn QaD Qc2m QbV QaCr Qab QaA.
Theorem Yiqh {F}(start w t:state 64 F)lower bo cell rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n cell+8<=w2n bo+88 ->reached QG.entry_call start YhS w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->evaluate(YhS,w)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall en z out,(forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg) ->Yj en=Yj w ->reached YhS w Ybe en ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->memory z cell=memory en cell) -> (forall en z out u v,reached YhS w YeJ u ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->reached QG.entry_call start YeJ u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->Ya u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(Yba,u)=(None,v) ->lower<=clock v ->memory v cell=memory u cell) ->memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Self:reached YhS w Ybfp w)by(apply reached_root).
change(evaluate(Ybfp,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:Ybfp=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Ybfo)by reflexivity;rewrite Binding in Self,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&body&ls&rt&val&z&last&Args&Look&En&Call&Post&Tail&Frame&Clock).
destruct route_callers as(_&_&_&_&Fn&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in*.
destruct(Yza en z val C Call)as(out& -> &Heap&_).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in*.
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Suffix).
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Local:reached YhS w YeJ u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached QG.entry_call start YeJ u)by(exact(reached_trans _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(YaE Yba _ _ _ _ eq_refl Suffix)as(v&Inc&Mark).
assert(AtMark:reached QG.entry_call start YoK v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(YdIk start en lower M B U P(reached_trans _ _ _ _ _ _ Root En)ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b&h&Bo&Hp&Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as<-.
rewrite Heap in Hp;injection Hp as<-.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbM _ _ _ _ _ Inc Logic.I)as(x&q&l&sh&value&end_&_&_&_&_& ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(YhPu start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia)Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal(fun s=>memory s cell)Frame:memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local(reached_trans _ _ _ _ _ _ Root En)Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg).
{ intros msg LocalMsg;cbn[extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En(reached_trans _ _ _ _ _ _ Root En)Call Tz Name).
Qed.
End QchX.
Module QchY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbg QaW Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdh QaW Qfi QzP QtR QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QHK Qai1 QdW QdG Qab QzP.
Theorem Yiqi input ctxt s0 k sys ptr key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycuo input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YJ _ _ C _ _ Visit)as Cs;destruct(Ycu5 key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yai _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Definition Yiqj key:=keeps_key key YFg(Yh guestFn_process_unchecked_system_transaction) &&keeps_key key YFg Yon&&keeps_key key YFg YhV.
Example previous_system_target_checks:forallb Yiqj YuR=true.
Proof. vm_compute;reflexivity. Qed.
End QchY.
Module QchZ.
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
Import QG QN QT QJ QQ Qae QaT Qa0 Qc4 QaL QpK QeF Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr QxE QaX Qai QeS QaYN QaYP.
Import QjO.
Theorem Yiqk {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yec 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ytx start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(YcuU start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
pose proof(YcuY start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
assert(F2:older_words second done_ base).
{ apply(YcuP second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_&_&_&K0);destruct F1 as(_&_&_&K1).
rewrite(F2 cell Above Below);change(memory(Yj second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(Yj mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End QchZ.
Module Qcha.
Import Qay QaV Qai.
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
Import QQ Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qhf QbY Qab Qay Qau Qfw Qa0 Qa8.
Import alignment.
Import QbG Qcq QbL QMM QsJ QsR Qbk Qy0 QxE QAz QcX QchZ.
Theorem Yiql input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st cell=memory sys cell/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 st bs pl rows n bo arr tx log builder/\exists result,Yj result=Yj last/\Yd68 sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd69 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M(Yac _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YcuQ _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya3 second bs pl rows n bo arr tx log builder)by(change(Ya3(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd66 second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st cell=memory sys cell)by(exact(Yiqk start sys mid mark after second st target cell lower tx h M(Yac _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End Qcha.
Module Qchb.
Import Qas QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qa5.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QbG Qcq Qhp QhG QcY QcX.
Import alignment.
Import QvQ Qj9 Qai1 Qjb QuP Qa5 QsJ QtR.
Theorem Yiqm input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqm _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yj last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3m en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YdYo start sys key M(Yac _ _ _ D)Sys Member)as(p&post&nib&_&Nib&Nlo&Sp&_&Post&Look&_);rewrite Bound in Look;injection Look as<-.
assert(88<=w2n cell)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(YkF before done_ cell rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yj last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(Yj before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept(n2w 88)(w2n bs+80-88)cell);[change(memory(Yj en)cell=memory st cell);now rewrite Entry|left;unfold YbC;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qchb.
Module Qchc.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR Qy0 Q7d QhX QBo QIk Qcg Qcha Qchb QtR.
Theorem Yiqn input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin cell=memory sys cell/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 lookup bs pl rows n bo arr tx log builder/\Yd67 sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(Yiql input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd6E input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya3 result bs pl rows n bo arr tx log builder)by(change(Ya3(Yj result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(Y0e start lookup next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya3 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd3P result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(YdZQ lookup codefin bs pl rows n bo arr tx log builder cv cell(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep cell ltac:(lia));change(memory(Yj result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(Yiqm input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia)Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qchc.
Module Qchd.
Import QaC QEH Qbs Qay QaV Qai.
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
Import QQ QY Qbx Qgy Qg4 QbH QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac Qhf Qan Qbx QbY QdW Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import QbG Qcq QbL QsJ QsR QR6 QLQ QQi QQ5 QDn Qcg QdV Qa9 QahV QaiV QdW QjY Qchc QtR.
Theorem Yiqo input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGT sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper cell=memory sys cell/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys YhS wrapper/\ evaluate(YhS,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yal bs tx/\w2n YG<=w2n bs) /\Ya3 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Yc8 wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(Yiqn input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ym4 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd6O lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya3 ready bs pl rows n bo arr tx log builder)by(change(Ya3(Yj ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd6H YHt Yl5 YhS ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y3v sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Ycxw input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YIS _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdXe _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(Yctp sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdZS start wrapper msg target lower M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(Yj ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y7Q ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(Ycy1 ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qchd.
Module Qche.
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
Import QaA Qdm QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qax Qhf QaD QaA QbY Qab Qau Qfw.
Import Qas Qa8 QaP.
Import alignment.
Import QIy Qdm QeA QaD Qax QaA QwO.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition Yiqp:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma Yiqq {F}(en z:state 64 F)rv:evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq Yevr(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yiqp),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaE Yevr _ en z rv eq_refl Run)as(mid&Fresh&Rest).
pose proof(Ykz _ _ _ _ Fresh)as Nz.
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&sh&v&last&_&_&Call&_&Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(Yaod _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(args&p&locals0&shape&val&result&finish&_&_&Code&End& ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End Qche.
Module Qchf.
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
Import QbF QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import QdW Qb8.
Local Definition Yiqr(p:prog 64):=match p with|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") &&bool_decide(k=strlit "beacon_roots_address") |_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]Yiqr YaO YjV.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yiqs {F}(start b:state 64 F):code start=Yi ->reached QG.entry_call start YjV b ->reached QG.entry_call start YaO b.
Proof.
intros C At;destruct(YeW _ _ _ _ _ _ beacon_invocation_parent C At)as(s&P&q&u& [= <-] &E&_& <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_& ->)|(Bad&_)];[exact P|discriminate Bad].
Qed.
End Qchf.
Module Qchg.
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
Import QY QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QaJ QbY Qb8 Qab Qau Qfw Qb0v Qb0w Qche Qk7.
Theorem Yiqt input ctxt s0 k b en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)en ->clock en=clock b-1 ->lower<=clock en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\Yecx en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(Yecy input ctxt s0 k en lower D(reached_trans _ _ _ _ _ _ Visit At)Cut Prior Saved)as(b' &first&bo&B&F&Bo&Tables& [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(Yfo start b' b(evaluate_decls_functions _ guestAst s0 D)B Visit));subst b'.
destruct Later as(v&mid&tail&Call&Frame&Ct&R&Path).
pose proof(Qche.Yiqq first mid v Call).
pose proof(Yay _ _ _ _ F);pose proof(Yay _ _ _ _ Path);lia.
Qed.
End Qchg.
Module Qchh.
Import Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QbV QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY QdW Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ QbV QtR Qai1 Qb0v.
Import Qeg.
Import QUT QdW QT QK4 QJ Qab QDz QN QG QTs QcHy QcI2.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QKy Qc3c.
  Definition Yiqu(start b:state 64 HostMemory.HostMemory)lower:=forall ls rv fin,let sys:=set_locals ls(dec_clock b)in Yx1 Yk7 b sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->Yecx sys bo ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) -> (forall pl,Ya b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->YOO start sys lower cell/\ (forall u v,reached body sys YeJ u ->evaluate(Yba,u)=(None,v) ->memory v cell=memory u cell).
End Qchh.
Module Qchi.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qai1 Qjb QuP Qa5 QcY Qhp QhG Qae Qad QcX Qag ProtectedGlobal Qai Qah Qaw Qab QY QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qan QtR.
  Theorem Yiqv input ctxt s0 k sys key cell p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->reached body sys p s ->exists nib,FLOOKUP(globals s)YaG=Some(ValWord nib) /\ w2n nib+64<=w2n cell/\w2n YG<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdYo start sys key M(Yac _ _ _ D)Root K)as(x&post&nib&_&Nib&Nlo&Sp&_&Post&Lookup&_).
rewrite Bind in Lookup;injection Lookup as<-.
pose proof(YJ _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
Theorem Yiqw input ctxt s0 k sys key cell lower en last hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord cell) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached body sys after_block_read en ->Yn en hp ->w2n hp<=w2n Yy ->w2n cell+8<=w2n hp ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(Yiqv input ctxt s0 k sys key cell _ en D Root K Bind At)as(nib&Nib&Lo&Sp).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Site)as C.
apply(YkF en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End Qchi.
Module Qchj.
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
Import QqP QEU Qcc Qe3 Qcq Qas Qai1 QjY QavQ Qan Qcb QG QN QT QJ QY Qai QU Qay Qab Qun Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy3:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import Qaw4 QfQ QKW Qat Qay Qb8 QaJ Qchi QtR QbG.
Theorem Yiqx input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbT sys bo arr pl rows n bs cell ->Ya3 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall name,List.In name YuR ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(Yay _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yiqv input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)as(nib0&N0&Nlow&Sponge).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:YC base len cell).
{ unfold YC,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n cell)by(left;lia).
refine(proj2(YeFI bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr input ctxt s0 k out en last target lower rv(fun st=>memory st cell=memory en cell)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(Yiqw input ctxt s0 k sys name cell lower v z h ret D Root Member Bind U P AtW Hp High ltac:(unfold YC in W;lia)Witness TimeZ).
Qed.
End Qchj.
Module Qchk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qcq Qas QDm Q7l QhA Qlh Qod Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC QZU Qavg Qacc Qvz Qaa Qow Qmm QkG QEB Qck Qag Qdl Qa9 Qba Qcw Qat QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavh Qb8 Qcc.
Import Qchj QtR.
Theorem Yiqy input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbT sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->exists post last YJQ,reached YaM s Yxo post/\ evaluate(Yxo,post)=(YdN raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (Yao post msg 152 first/\Ydu post child msg) /\ YaW post bs tx msg fence first owns/\ forall name,List.In name YuR ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycn s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFp raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFW s msg bs Inputs)Run)as(call&end_&recipient&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
rewrite TargetWord in Word;injection Word as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxo,call)=(YdN raised rv,end_))in R.
destruct(YFX raised YaM s call end_ _ _ _ _ _ _ _ target rv(proj1 Mc) (Yis(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaW ent bs tx msg fence first owns).
{ change(YaW(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a).
{ intros a A;destruct(Yyv bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base&len&Region&W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:YgD ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YBr s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEW input ctxt s0 k out sys s ent ef target lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaW post bs tx msg fence first owns).
{ change(YaW(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Ypg post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YBr ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yao post msg 152 first/\Ydu post child msg).
{ assert(Observed:forall a,Yll s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbJ _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YC].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
- destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yai _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtQ child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YC.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(Ypg ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YTz ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(Yiqx input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val D Beacon PlLocal Out Sys(reached_trans _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut keyName Member BindCell)as Saved.
change(memory(Yj post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(Yj ent)cell=memory s cell);now rewrite En,Same.
Qed.
End Qchk.
Module Qchl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavd Qa9 QhA QawD QIk QqP Qun Qavc QwH QtL Qfn Qaw QDg Qbs QbB QhJ QawC QJC Qava Qavb QaC Qacc QWe QdB Qay QxO Qcb Qah Qan Qai QaD Qac QY QawB Qaw4 QaJ QbG QcP Qas QN QT QJ QG QQ QaT Qae Qab QU Qat Qh7 Qhx.
Import lemmas.
Import QaD.
Import Parameters.
Import alignment.
Import QaX Qat Qac QbL QhJ QQu Qbb QaYU Qay QDn QawE QawD QawC QIk QcP QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
  Import QbqL Qchi QtR.
Theorem Yiqz input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in owns base len ->YdF(YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YC base len a ->(exists name,List.In name YuR/\FLOOKUP(globals sys)name=Some(ValWord a)) ->reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(YeFO bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Ypg en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFA input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(Yay _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0&os&fs&Hp&_&Hi&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Region)as(_&_&Top).
destruct Low as(name&Member&Bind).
exact(Yiqw input ctxt s0 k sys name a lower en last h0 v D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia)End Ct'). }
split.
- exact(Yd74 input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEQ input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yir0 input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in owns base len ->YdF(YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YC base len a ->(exists name,List.In name YuR/\FLOOKUP(globals sys)name=Some(ValWord a)) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\memory z a=memory s a).
{ apply(Yiqz input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a Cover CellFit BufFit KeyFit D Owned Region Word Low Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\memory mid a=memory b a ->Catalog t/\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yj t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Ypg b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ pose proof Group as(h0&os&fs&Hp0&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as<-.
destruct(Bounds base len Region)as(_&_&Limit);apply Keep;destruct Word;lia. }
split.
- exact(YIF b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDb b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yir1 input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in owns base len ->YdF(YbC bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YC base len a0 ->(exists name,List.In name YuR/\FLOOKUP(globals sys)name=Some(ValWord a0)) -> (w2n a0+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a0) ->reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaM dispatch ->reached YaM dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Yt0 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YFk HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\memory mid a0=memory s a0).
{ apply(Yir0 input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0 Cover CellFit BufFit ltac:(lia)D Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Ypg code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo1 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Ywd input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(Yh3O code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Result.
change(memory(Yj t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qchl.
Module Qchm.
Import QaC QaV Qai Qaa.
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
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qan QbY Qcb Qb8 Qab Qay Qau Qfw Qa8 Qat.
Import alignment.
Import QbG.
Import alignment.
Import Qa9 Qdl QbU QZs QacC QEQ Qg7 QacN Qas Qbm QxD Qca QawF Qvz QJC QaG QhA Qmm Qb8 QbG Qao QacK QZ Qchl QtR.
Theorem Yir2 input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:let owns:=Yaj parent key stop in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch Yld copied ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YF dispatch child ->Yd9 child ->YH child ->Yl dispatch child 112=Word msg ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yao copied msg 152 first ->Ydu copied child msg ->YaW copied bs tx msg fence first owns ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YC base len a -> (exists name,List.In name YuR/\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->88<=w2n a ->w2n a+8<=w2n msg ->evaluate(Yld,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab&Ec&Wc&Fd);rewrite(proj2 First)in Fd;injection Fd as<-.
assert(Slot:Yao copied child 168 first)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h&old&fresh&warm&Hp&_&Max&BsEnd&TxEnd&GapF&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88/\len=w2n msg-88 ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YG)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YsX key stop parent Al Gap)]).
destruct(YeFT copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)as(warmed&fin&Warm&TailRun&Back&Kw&Gw&Cw&WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last0&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YQs:=ex)in*end.
assert(Tm:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YQs)by(exact(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YQs eq_refl(conj Gw Cw))).
pose proof(Yir1 input ctxt s0 k out sys dispatch YQs ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D(or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region)Word Above Apart Out Sys Scope(reached_trans _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in*end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(reached_trans _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yj last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qchm.
Module Qchn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqP QEU Qas QDm QhA Qlh Qao QaL Qbm Qcb Qan Qay QZ Qab Qai QaV Qah QU QN QT QJ QQ QG Qac QY QaC Qavg Qvz Qow Qmm QkG Qdl Qa9 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavh Qb8 Qcc.
Import Qaw8 Qaw9 QqP Qun Qca Qaw Qchk Qchm QtR QbG.
Theorem Yir3 input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbT sys bo arr pl rows n bs cell ->reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN raised rv,t) ->lower<=clock t ->forall name,List.In name YuR ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n YG<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Ms);apply(Ycn s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Yiqy input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)as(post&last&val&Next&Tail&End&Msg&Code&Gr&Cat& (Slot&Wh) &Ready&Prefix).
pose proof(YaP _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yj t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite<-(Prefix name Member Bind).
refine(YeFL start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(fun x=>x=cell)M(Yac _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs&PlLow&PlEnd&_) & (index&previous_heap&key0&j&owner&tab&_&Key0&_&_&_&LogStart&LogEnd&BoEnd&_) &_&_).
destruct(Yo1 input ctxt s0 k out _ sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key0;injection Key0 as<-.
pose proof(Ywd input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
assert(W:YC base len cell).
{ unfold YC,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n cell)by(left;lia).
exact(Yir2 input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W(ex_intro _ name(conj Member Bind))Apart Above L Copy).
Qed.
End Qchn.
Module Qcho.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qcc Qas QfG Qfv QaH Qcb Qai Qab QU QN QT QJ QG QY Qavp QaG Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qavx Qan Qavy Qao QaG Qavz QaJ QfQ Qb8 QqP Qun Qaw4 Qchn QtR.
Theorem Yir4 input ctxt s0 k b out sys lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->lower<=clock(snd(evaluate(body,sys))) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->w2n YG<=w2n cell -> (exists name,List.In name YuR/\FLOOKUP(globals sys)name=Some(ValWord cell)) ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->memory t cell=memory s cell) ->YeEx sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp(name&Mem&Bind)U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(YeEz input ctxt s0 k sys lower bs pl rows n bo arr cell(fun a=>a=cell)D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo1 input ctxt s0 k out body sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(Yay _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeF6 input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)as(nib&Nib&Nlow&Sponge&PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(Yir3 input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns D Beacon Pl Target Tgt Prior Out(reached_trans _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End Qcho.
Module Qchp.
Import Qac Qah.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbU Qas Qai Qcb Qfv QaH QU QY Qab QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
    Import QaH Qb5C.
  Import Qbqh Qbqj Qc3c Qavx QXB Qbo5 QZ Qavy QaV.
Theorem Yir5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8H sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA actual ->Ya actual(strlit "msg")message ->evaluate(YaA,actual)=(Some(panSem.Return(ValWord frame)),final) ->w2n cell+8<=w2n message ->YeEx sys lower bs pl rows n bo arr cell(fun a=>a=cell) ->YOO start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Yh3t input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3x input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(Cs:code sys=Yi)by exact(YJ _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YPa;[exact Cs|eapply reached_trans;[exact Here|apply Yrl]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(Yrl after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _<-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as<-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yl after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa ltac:(destruct Ca as(hp&parts&records&zones&CD&CT&CI&CF&Bound&Regions&Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj(proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads))))))))cell eq_refl Low)as Keep.
assert(en=process)by exact(YeEw sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _<-.
change(memory(Yj mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End Qchp.
Module Qchq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q5y Qcc QG Qb8 Qai1 QtR Qcg QQ Qah QJ QN QT Qac Qab QY QU Qaw Qai Qan Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7.
Import Qai1 QtR QchY Qaw.
Theorem Yir6 input ctxt s0 k b sys lower key addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Yj sys=Yj b ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->List.In key YuR ->FLOOKUP(globals sys)key=Some(ValWord addr) ->exists bo arr pl rows n bs,Ya b(strlit "pl")pl/\ w2n YG<=w2n addr/\w2n addr+24<=w2n bs/\YbT b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(YeF7 input ctxt s0 k sys lower D Sys Time U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yfo start b b'(proj1 M)At At')as<-.
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
destruct(YdYo start sys key M(Yac _ _ _ D)Sys Member)as(x&post&nib&_&_&_&Above&_&_&Lookup&_).
rewrite Bind in Lookup;injection Lookup as<-.
destruct(Yiqi input ctxt s0 k sys addr key D Sys Member Bind)as(b0&B0&High).
change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as<-.
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(Ym4 input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YD bs)+64<=w2n arr+128).
{ pose proof J as(h0&key0&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(Yyf first b bo arr pl rows n bs addr(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yl(Yj first)pl 48=Word rows/\Yl(Yj first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End Qchq.
Module Qchr.
Import Qb8V Qb8U QcCj QbXy QcCW Q9x QHG Qchi Qno Qem QjT QFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qai Qfv QaH Qab QN QT QJ QG Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import QzJ FrameIterationWork Qb5i.
Import QN Qb5C Qfv Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import Qas Qfy QJ.
Import alignment.
Import Qai.
Import panLang.
  Import Qt8 Qai.
Import list.
Import pan_commonProps.
Import QT QJ Qas.
Import Base.
Import words alignment.
Import QT Qab QJ.
Import QG Qfy Qas.
Import QzJ Qt8.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6C.
  Import Qc3h Qaf QdW QG QY Qah Qaw QaT Qc6F Qb8D Qbq1 Qau Qc9i QQ Qab.
Import Qcho Qchp QawW Q1U Qb5C Qad QaJ Qc9j Qchq Qchh Q6j Qc3d Q5U QaH.
Theorem Yir7 input ctxt s0 k beacon lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yiqu start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yir6 input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)as(bo&arr&pl&rows&n&bs&Local&Sp&High&Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(Yhbx input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
destruct(YhRx input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
assert(Watched:Yf0E head bs pl bo cell).
{ destruct(Yiqv input ctxt s0 k sys key cell driver head D Root Member Bind(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as(nib&Ni&Gap&Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(Yf0D input ctxt s0 k sys driver head key cell D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Member Bind)|].
intros x X;rewrite Ni in X;injection X as<-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(Yay _ _ _ _ First);lia).
destruct(YXZ start beacon lower M(Yac _ _ _ D)U P Beacon Tb)as(pre&Rpre&ToB&BeB&_).
destruct(YYg input ctxt s0 k lower D U P pre Rpre ltac:(pose proof(Yay _ _ _ _ ToB);lia))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhRj input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(YgPC Yk7 sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(YhgV input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell(be+n2w 32)%w rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room(fun j=>YhgE Yk7 sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB Entry Root))as(_&Driver& (_&_&_&en&done&IncSite&Ev1&Keep) &_).
pose proof(Driver head endrun ret(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Drive cell Watched)as DriveCell.
split.
- destruct(YUX start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
pose proof HeadGroup as(h&_&_&_&_&_&Hi&Tx&Fe&Fm&Mf&Top&_).
change(w2n Yy)with scratchStart in Hi.
apply(Yir5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(Yesh sys bo arr pl rows n bs cell Pair)as S.
refine(Yir4 input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Time)S Cell Sp(ex_intro _ key(conj Member Bind))U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(YeFj input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)as(x&y&r&SiteX&Ex&Back&_&Words).
assert(x=head)by(exact(YXI sys x head(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root) (reached_trans _ _ _ _ _ _ Scope SiteX) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _<-.
change(memory(Yj t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(YDX sys u before(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)Here Tail).
assert(u=en)by exact(YDX sys u en(YJ _ start(proj1 M)_ _ Root)Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as<-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(Yiqv input ctxt s0 k sys key cell sys_body sys D Root Member Bind(reached_root _ _))as(nib0&Ni&Gap&_).
rewrite(Yka input ctxt s0 k sys sys_body sys D Root(reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as<-;exact Gap.
Qed.
End Qchr.
Module Qchs.
Import Q6Q QOc Qb9L QQw QcA Q9y QtQ QMQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QZ QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Yir8(sys:S)bs tx arr low:Yhad sys bs low ->Yin7 sys bs tx arr(fun q=>forall c len,YV q c len ->w2n low<=w2n c).
Proof.
intros(bw&Name&Term)z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_&_&_&_&_&Rows&_&Good&_).
destruct(YAu _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&Ib& (_&Field) &_).
change(Yl z bs 32=panSem.Word(Yq br))in Field.
rewrite Slot,Field in Name;injection Name as<-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:YaD sys h0 br).
{ destruct(Good br Ib)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yf8 z sys h0 h0 _ _ _(table_lanes br)_ Contents(N.le_refl _)Key eq_refl Dom Byte Same). }
destruct(Y4a sys z h0 br _ _ Live Term(eq_sym Dom) (fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))as(ns&nx& (_&Nodes) & (_&Next) &Values).
destruct Hit as(tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value).
rewrite Field in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value) (Yuo z h0 q c len(YaQ z h0 q Ready)Seg)).
Qed.
End Qchs.
Module Qcht.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End Qcht.
Module Qchu.
Import Qae.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import QZQ QW1 QQw QcA Qau QlL Qms Q77.
Open Scope N_scope.
  Lemma Yir9(s sys:state 64 HostMemory.HostMemory)bs hp tx:Yim2 s sys bs hp ->Yn sys tx ->w2n hp<=w2n tx ->exists bound,YiB sys(Yc2(YRI bound)) /\ forall q,YAG s bs(Yq q) ->YaD s hp q ->forall c len,YV q c len ->w2n bound<=w2n c.
Proof.
intros(bound&dir& (_&bw&Slot&ns&nx& (_&Nodes) & (_&Next) &Values) &Low&Reads)H Le.
exists bound;split.
- refine(YiZn sys dir bound Reads _).
intros p P;unfold Yn in H,P;rewrite H in P;injection P as<-;lia.
- intros q(tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value)Ready c len Seg.
rewrite Slot in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value) (Yuo s hp q c len(YaQ s hp q Ready)Seg)).
Qed.
End Qchu.
Module Qchv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import QaC Qb3 Qas QbU Qbpn QKn Qab Qkf QaQ Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YirA(x tailfin before b:S)bs pl rows n bo arr tx log buf msg fence first packet stop(extra:word 64->N->Prop)c len:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->Ycb x tailfin bs tx msg fence first ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k YrX ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->Yj b=Yj before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->extra c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h&os&fs&ws&H&A&Max&BL&TL&MF&_).
assert(Own:ext packet(w2n stop-w2n packet))by(left;right;auto).
pose proof(Yh2Z tailfin before bs tx msg fence first ext packet _ T Own ltac:(lia)ltac:(lia)ltac:(lia)Room ltac:(pose proof(w2n_lt stop);lia) (Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Pub.
refine(Yd3 b bs tx msg fence first ext _ _(Ya4 before b bs tx msg fence first Frame ext Pub)).
intros p k[O|[-> ->]];[now left|now right].
Qed.
End Qchv.
Module Qchw.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QZQ Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End Qchw.
Module Q5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QT QQw QtQ Qc0 QN QUH Qau QcA Qdl QnO QIN Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yze(sys:S)bs tx arr(owns:word 64->N->Prop)b len:=owns b len \/exists q,target_clear sys bs tx arr q/\YV q b len.
Theorem YXp(sys head:S)bs tx arr msg fence first owns:88<=w2n bs ->account_snapshot sys head bs tx ->Yaw head ->YbG head msg ->YaW head bs tx msg fence first owns ->YaW head bs tx msg fence first(Yze sys bs tx arr owns).
Proof.
intros Low Snap Links(Aa&Ak) (hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(q&Clear&Seg)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_&_&End).
pose proof(Yuo head hp r c k(YaQ head hp r R)Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+apply in_app_or in Peer as[J|J].
*assert(Ready:forall z,List.In z old ->YaD head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear))head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhRk _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Floor spec(Yq r)Member Slot);left;lia.
+pose proof(YCi head msg warm W Aa Ak r Hot);left;lia.
- intros b len[Owner|(q&Clear&Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L&Size&End);lia.
Qed.
End Q5f.
Module Qchx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavJ QnS QaC Qas QKn ProtectedGlobal Qa2 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc2p Qqv QaQ QBT QavM.
Theorem YirB {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->YFK s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yk0,s)=(Some(panSem.Return rv),t) ->Y7 t bs tx msg fence first owns/\ YFK t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Yk0(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeDg s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YeDV s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+refine(YhQ0 s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg ltac:(lia)_ _ Domain Byte Same);apply Keys;cbn;tauto.
+intros a Small;apply Keep;[lia|now left].
Qed.
End Qchx.
Module Qchy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavI QaX QaH Qbv QjV Qas Qbs Qdl QbU Qacc QaC QwH Qvz QZ QU Qab Qac QQ QJ.
Open Scope N_scope.
Import QDM Qchx.
Theorem YirC {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaW en bs tx msg fence first(Yaj owns packet stop) /\ YgD en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\(let Inv:=YeFl bs pl rows n bo arr tx log buf cell directory msg fence first floor(Yaj owns packet stop)in Inv mid ->Inv t/\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDe s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(Ypg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDb s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(YcyT s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(YeFm mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt&Pc).
destruct(YirB post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc&Words).
split;[exact(YeFm last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qchy.
Module Qchz.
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
Import Qdl QbU QavS Qcc QaC Qcq Qas QqK QKv Qnh QDm Qa9 QAw QbV Qbv QaH QfV QcU Qfn Qbe Qan Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV Qvz QaL Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qchy QDM.
Theorem YirD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\(let Inv:=YeFl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in Inv mid ->Inv returned/\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YirC wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBr call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)as(process&mid&frame&top&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7Q wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDr wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQK wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2W wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaT _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qchz.
Module Qci0.
Import Qau.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QJ Qfv QN Qchz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
End Qci0.
Module Qci1.
Import QcTT.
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
Import QZ Q0d QN Qau QaT Qc0 QBA QlP Qaa Qa8 Qat QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YirE t before bs pl rows n bo arr tx log buf msg fence first packet stop:YlJ t before bs pl rows n bo arr tx log buf msg fence first packet stop ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->account_snapshot t before bs tx.
Proof.
intros((h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_& (Gr&_) &_) &Dom&Byte&Write&_)Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->Yl before bs i=Yl t bs i).
{ intros i Bound;unfold Yl;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->Ybi t h q/\Ycd(YV q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R&Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet(w2n stop-w2n packet)b k(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold YC in Cell;unfold YU in Away;rewrite Yo in Cell by lia;lia. }
exact(Y5R t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End Qci1.
Module Q5s.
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
Import Qcw QZ QaG Qb6 Qd6 QcPg Qja QjB Qjx Qb1 QN Qat Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Y1J {F}(s:state 64 F)bs msg(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) -> (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl s msg 32=Word ptr) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->YjB s msg owns/\ (Yoe(Yc9 s) ->Ypv s bs msg(Yc9 s)) /\ YnF owns s.
Proof.
intros Ptr(key&Low&High&Name)Fit Area.
assert(Query:Yca 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YC;rewrite(YoB key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Ymx _ e r _ Ch _(spill_root(Yc9 s)e r Tag))as Eq.
injection Eq as ->.
apply YiH7;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
End Q5s.
Module Qci2.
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
Import Qb8 QEG QeD QT Qag Qfw Qb2 QfU QeW Qai Qaf QJ Qab Qre QN QG QTs Qk7.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example directory_checks:keeps_key(strlit "bal_accounts")YhP Ylt=true/\ keeps_key Ybv YhP Ylt=true/\ keeps_key(strlit "bal_accounts")YhP body=true/\ keeps_key(Yag true)YhP Ylt=true/\ forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma YirF input ctxt s0 k beacon u sys args lower p head dir buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->reached Ylt beacon Yju u ->Yx1 args u sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached body sys p head ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->w2n dir<=w2n buf/\ (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord ix) ->w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(Ycxi input ctxt s0 k sys lower D Root Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&Site&Frame&_&_&_&_&_&_&tab&key&hp&_&_&_&_&Key&Init).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
assert(b=beacon)by exact(Yfo start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yj first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yj first))Ybv=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yj first))(Yag true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A&B&S&K&Closed).
rewrite(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _(YJ _ _ C _ _ Root)S Path))in Name.
destruct Ent as(vs&fn&ls&rt&_&_& ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)Ybv=Some(ValWord buf))in Buf.
pose proof(YJ _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)Ybv=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as<-;rewrite Buf in Key;injection Key as<-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(Yag true)=Some(ValWord ix))in Ix.
rewrite(proj2(Yai _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yag true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as<-;lia.
Qed.
End Qci2.
Module Qci3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qe3 QT QQw QIE QtQ Qc0 QN QUH Qau Qay Qae QdJ QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriorInner.
Context(sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended:= (fun b len=>extra b len \/YV q b len).
Lemma target_mark_layout(s:S):target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb7 s tx ->YcK bs pl rows count bo arr tx log buf extra s ->YcK bs pl rows count bo arr tx log buf extended s.
Proof.
intros(Span&_&_&Block)Snap Tx(Active&Bounds&Apart).
split;[exact Active|split].
- intros hp Ptr b len[E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Range).
destruct Active as(h&old&fresh&H&_&_&_&Fit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1(Range bs 80(or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L&K&F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k[E|Seg]Piece.
+exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+apply in_app_or in I as[J|J].
*assert(Ready:forall r,List.In r old ->YaD s hp r)by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhRk _ _ _ _ Fresh J)as(spec&Member& (_&Slot) &_).
pose proof(Tx spec(Yq item)Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(Yuo s hp item c k(YaQ s hp item Ready)Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.
Context(cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
End PriorInner.
End Qci3.
Module Qci4.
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
Import QhV Qcb Qe3 QqP QT QU Qan Qah QQ QcY QIE Q9J Q5r Q55 QUb Qun QJC Qac Qai QJ Qab QtQ Qhj Qci3 Qc0 Qfn QhJ QY QN Qat Qau QG Qay QlP QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->YcK bs pl rows n bo arr tx log buf(Ynx(YpM bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb7 s tx ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycd(YV q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ynx(YpM bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/YV q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span&Gap&_).
assert(Q:query_owned wide addr).
{ destruct(YehH(YpM bs pl rows n bo arr tx log buf)addr Al Fit)as(F&Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0&len&R&C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor wide nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia)Cell Buf ltac:(lia)U P Full(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan)Q eq_refl Get TimeMid)as(Layout&Catalog&Keep).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Final.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(Yo1 input ctxt s0 k out YsY code_entry D Out Hit)as(block&NameB&KeyB).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as<-.
pose proof(Ywd input ctxt s0 k out YsY code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide(YD bs)64)by(left;left;split;[apply active_key_region|lia]).
destruct(Yeks bs pl rows n bo arr tx log buf wide code_entry post v(path_mapped _ _ _ _ Mo Hit)Layout Own KeyB ltac:(lia)ltac:(lia)CodeRun)as(_&Words).
intros c len x Seg CellX.
change(memory(Yj t)x=memory s x);rewrite Final.
refine(eq_trans(Words c len x(or_intror Seg)CellX _) (Keep c len x(or_intror Seg)CellX)).
destruct(Gap(YD bs) (Ydl(YD bs)arr)c len(conj eq_refl eq_refl)Seg);unfold Ydl in*;unfold YC in CellX;lia.
Qed.
End Qci4.
Module Qci5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qbl Qas Qe3 QZ QT QU Qaa QcP Qb3K QQ Qbh QIE QbG Qcy QEE QcTT QC8 Qc0 QaK QN Qat Qau QaT Qae QbC Qa0 QcN QcA Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YirG(s t:state 64 F) (in_block:bool)row tab key value ret:YcK bs pl rows count bo arr tx log buf extra s ->Yaw s -> (in_block=true ->row=YaJ) ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Ydd s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,YcM key(record_key_size row)a ->exists b len,combined b len/\YC b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaR s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya9 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya9 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YemQ s t hp combined pre item post key value ret M Arg K V Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->forall b len x,YV q b len ->YC b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybi s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->Yl t bs i=Yl s bs i).
{ intros i Low;unfold Yl;apply(W bs 80);[left;left;left;auto|].
unfold YC;rewrite Yo by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(Yl s bs 72=Word tab)in Slot.
assert(SlotI:Yl s bs 72=Word(Yq item))by congruence.
split.
+refine(YiQp s t bs tx hp old fresh[]Block Tx Ready _ End _).
*now rewrite app_nil_r.
*intros b len x[(-> & ->)|[(-> & ->)|(q&I&Ne&_&Seg)]]Cell.
-- exact(W bs 80 x(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x(or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(Yq item=theWord(Yl s bs 72));now rewrite SlotI.
+refine(YiQs s t bs tx hp stop item(YdP item a) (proj1 Live)SlotI(proj1 New)_ ltac:(lia)eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y5R s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(Ybq _ _ _ _ _ Tx Member)as(xs&r&ys&EF& ((_&Sl) &_)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(Ya9 s hp hp item r(proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End Qci5.
Module Qci6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QeF QhV QfJ QcgT Qcw Qcb Qas Qe3 QqP QauV QZ QT QU Qaa Qah QQ Qbb QIE Q5r Q55 QUb Qun Qac QJ Qab Qci5 QcTT Qc0 QY QN Qat Qau QG Qay QaT Qae QbC Qa0 QcA Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Local Abbreviation body:=(Yh guestFn_get_code).
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcK bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma YirH(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->Yaw s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yj en));rewrite Entry;exact Layout).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,extra b len/\YC b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YC;rewrite(YoB addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
refine(Yd5 s fin t bs tx Exit(Ycg s en fin bs tx(Yd5 s s en bs tx Entry(Yjh s bs tx))_)).
exact(YirG bs pl rows n bo arr tx log buf extra en fin false row(Yq item)addr(n2w 1)rv Le(Ycc s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.
Lemma YirI(s t:state 64 F):layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n addr)52 ->account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_&Gr&_) &_)Low Bound D B Around.
refine(Y5R s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yl;apply Around;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Away).
split;[exact(YaQ s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len(QhV.active_key_region _ _ _ _ _ _ _ _ _)Seg)as[L|R];unfold YC in Cell;lia.
Qed.
Theorem YirJ(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yaw s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(YeBQ s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- exact(YirI s t Layout Low Bound Dom Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yekq s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Yekr bs pl rows n bo arr tx log buf extra u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm&_).
refine(Ycg s u t bs tx(YirI s u Layout Low Bound Dom Byte Around) (Ycg u mid t bs tx _(YirI mid t Lm Low Bound Df Bf(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(YirH u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h&_&_&H&_) &_).
assert(Hu:Yn u h)by(unfold Yn;now rewrite Gl).
refine(YioN s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Theorem YirK input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)sender in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yaw s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(Yo1 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Ywd input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(YirJ bs pl rows n bo arr tx log buf regions s t rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qci6.
Module Qci7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavN Qe3 Qas Qau QeF QqS QbC QcP QbG Qa0 QaT Qbl QZ QU Qab QN QT QJ QQ.
Local Opaque evaluate Yi guestAst.
Import Qava QcX Qj9 Qa0 QaP QJC Qa8.
Import QIE Qb3L Qco.
Import QfJ Qci5 Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Lyt:= (YcK bs pl rows count bo arr tx log buf extra).
Lemma YirL(s t:state 64 F)addr ret:mapped s ->Lyt s ->Yaw s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
assert(Le:Yaw ent)by exact(Ycc s ent En Links).
refine(Yd5 s fin t bs tx Exit(Ycg s ent fin bs tx(Yd5 s s ent bs tx En(Yjh s bs tx))_)).
exact(YirG bs pl rows count bo arr tx log buf extra ent fin true YaJ(Yq item)addr(n2w 1)v L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma YirM(s t:state 64 F)addr:mapped s ->Lyt s ->Yaw s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yec 8 "addr",s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
assert(Le:Yaw ent)by exact(Ycc s ent En Links).
refine(Yd5 s fin t bs tx Exit(Ycg s ent fin bs tx(Yd5 s s ent bs tx En(Yjh s bs tx))_)).
exact(YirG bs pl rows count bo arr tx log buf extra ent fin false row(Yq item)addr(n2w 1)v L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End Qci7.
Module Qci8.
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
Import QfJ QcQC Qas Qe3 QT Qag QU Qan Qah QQ QcY QIE QJz QJC Qava Qac Qai Qaf QJ Qab Qci7 QcXH Qc0 QY QN QG Qay Qco Qhp QhG Qjb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YirN input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=YcK bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yaw u/\account_snapshot s u bs tx)_ _ _ s t addr rv Ms(conj L(conj C(conj Links(Yjh s bs tx))))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W&Snap);split.
+change(Lyt(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Ycc u v Frame W)(Yd5 s u v bs tx Frame Snap)).
- intros u v key Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YemT bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark) (Ycg s u v bs tx Snap(YirM bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YemS bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark) (Ycg s u v bs tx Snap(YirL bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here(Lu&Cu&Live&Snap)Body Time.
assert(Nu:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YefD Here));exact Nib. }
destruct(YiIi input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
refine(conj Lv(conj Cv(conj(W Live)(Ycg s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp&old&fresh&Ptr&_&Hi&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiZt u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp(proj1 Lu)Ptr ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte _).
intros x Low End;apply(YkF u v x r(YJ _ _(proj1 Ms)_ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D(reached_trans _ _ _ _ _ _ At Here)Ptr Hi End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End Qci8.
Module Qci9.
Import QcXH Qci8 Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 QcY Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QJz QwH QtL Qfn Qbs Qaw QT QhJ QaD QbB.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcQC QfJ Qco.
Theorem YirO input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ Yaw t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcK bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YwS in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YirN input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved&Snap).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykd _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ Yaw mid/\account_snapshot b mid bs tx).
{ destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(Yjh b bs tx))))].
assert(E:reached QG.entry_call start YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yac _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y18 b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
split.
2:{ exact(YiZs b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Group Hp ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte(fun a _=>Keep a)). }
refine(Y8v b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yn in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W&More);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
refine(conj Lt(conj Ct(conj(Ycc mid t Result W)_))).
exact(Yd5 s mid t bs tx Result(Ycg s b mid bs tx(Yd5 s z b bs tx eq_refl(Ycg s en z bs tx(Yd5 s s en bs tx eq_refl(Yjh s bs tx))Snap))More)).
Qed.
End Qci9.
Module QciA.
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
Import Qcq QcQD QcgU QfJ Qcb Qas Qe3 QT QU Qan Qah QQ QcY QIE Q55 QUb Qac Qai QJ Qfn QhJ QY QN Qat QG Qay Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YsY:= (Yh guestFn_get_code).
  Lemma YirP {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->YcK bs pl rows n bo arr tx log buf(Ynx(YpM bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(Yeko s bs pl rows n bo arr tx log buf Group)as(_&Size&Apart).
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&_).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len[Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr G q I b len c k[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k ltac:(left;do 5 right;split;reflexivity)Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in*;unfold YU;lia.
Qed.
Theorem YirQ input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->YcK bs pl rows n bo arr tx log buf(Ynx(YpM bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ynx(YpM bs pl rows n bo arr tx log buf)addr).
destruct(YiIk input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor extra nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen) (YehH _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Final.
apply(Ycc post t Final).
exact(YioQ input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr D Out(reached_trans _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem YirR input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YirQ input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out Site(YirP s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QciA.
Module QciB.
Import Qci6 Qci9 QciA Qc0.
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
Import Qcq QcgU QfJ Qcb Qas Qe3 QT QU Qan Qah QQ QcY QIE Q55 QUb Qac Qai QJ Qfn QhJ QY QN QG Qay Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YsY:= (Yh guestFn_get_code).
Theorem YirS input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->YcK bs pl rows n bo arr tx log buf(Ynx(YpM bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ynx(YpM bs pl rows n bo arr tx log buf)addr).
destruct(YirO input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor extra nib addr a D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen) (YehH _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links&Snap).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YsY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(Ykd _ _ _ _ Ret)))as Final.
refine(Yd5 s post t bs tx Final(Ycg s code_entry post bs tx(Yd5 s mid code_entry bs tx eq_refl(Ycg s account_entry mid bs tx(Yd5 s s account_entry bs tx eq_refl(Yjh s bs tx))Snap))_)).
exact(YirK input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr D Out(reached_trans _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem YirT input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_ext_code_of)s ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yaw s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YirS input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out Site(YirP s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QciB.
Module QciC.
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
Import QaC Qas Qacc QIE Q55 QUb Qdl Qat Qae QcA.
Open Scope N_scope.
  Lemma YirU {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns -> (exists b len,owns b len/\w2n b<=w2n addr/\w2n addr+24<=w2n b+len) ->YcK bs pl rows n bo arr tx log buf(Ynx(YpM bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group(b&len&Own&L&R).
pose proof(Ypg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Group)as G.
destruct(Yeko s bs pl rows n bo arr tx log buf G)as(_&Size&Apart).
destruct Group as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Rows&_&Bounds).
destruct(Bounds b len Own)as(Lo&_&Hi).
split;[exact G|split].
- intros hp H c k[Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+assert(E:old=os).
{ refine(Yvu s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(Yvu s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q(in_or_app _ _ _(or_introl I)))b len x y Own Seg)as[A|A];unfold YU;lia.
Qed.
End QciC.
Module QciD.
Import HostMemory.
Import Qci4 QtQ QlP Qau Q58 Qc0 QciB.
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
Import QaC QfJ Qcb Qas QT QU QZs QacN QbU Qan Qah QQ Qa9 QxO QJC Qac Qai QhA QacC QJ QaV Qab QciA QciC QY QN QG QEQ Qay Qavg Qco Qvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr:=account_snapshot s t bs tx/\ (account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Ycd(YV q)s t).
Lemma target_step_trans sys s u t bs tx arr:target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A&L)(B&R);split;[exact(Ycg s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Ycg sys s u bs tx Seed A)q Clear b len x Seg Cell) (L Seed q Clear b len x Seg Cell)).
Qed.
Lemma target_step_frame sys s u t bs tx arr:Yj t=Yj u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap&Carry);split;[exact(Yd5 s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yj t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.
Lemma target_step_earlier sys s t bs tx arr:88<=w2n bs ->account_snapshot s t bs tx ->YLa s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L&Size&End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.
Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yaj base key stop in Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->w2n bs<=w2n key ->Yaw warmed ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ypd post/\ evaluate(Ypd,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ Yt0 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\ Yaw post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YsX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeEW input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(YFA input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(YirU ex bs pl rows n bo arr tx log buf msg fence first owns key(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YirQ input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YirS input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out Hit Layout(YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P Clear(Yd5 sys warmed ex bs tx eq_refl Seed) (proj1(Ycc warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(Yd5 warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl(Ycg warmed ex ef bs tx(Yd5 warmed warmed ex bs tx eq_refl(Yjh warmed bs tx))Snap)). }
2:{ exact(Ycc ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YFk bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QciD.
Module QciE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit QQ0 QQE.
Import QKh QDN Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw5 QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIv Qazq Qdu Qbc QaE Qbs ProtectedGlobal Qv8.
Import Qb9V Qb0m Qb9U Qb0l Qb9R Qb9S Qb0j Qb9T QRU QcF Qazs Qazr QSD QAI Qb0k Qb9Y Qb9a Qb9Z Qb0n Qi7 Qb9b QkJ.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
      Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yebo x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End RecordRead3.
End QciE.
Module QciF.
Import panProps.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QsR QaRa Qahp QtR QsJ QuP Qab Qag QU QG QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ycbk.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import SourceSemantics.
Lemma YirV {F}(start owner:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->Ya owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(YcRs start owner cell(proj1 M)Owned Target)as(name&Member&Bind).
destruct(Ycbl start owner(proj1 M)Owned)as(entry&final&ret&last&At&Run&Frame&OwnerPath&Code&Prefix).
destruct(YdYT start entry final name ret Member M Base At Run)as(ptr&nib&Name&Nib&Al&Nlo&Sp).
assert(Key:keeps_key name YFg YD8=true).
{ destruct sys_heap_checks as(_&_&_&_&Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold Y4V in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
symmetry;exact(proj2(Yai _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal(@globals 64 F)Frame).
rewrite<-GlobalEq,OwnerKey,Bind in Name;injection Name as<-.
exact Al.
Qed.
Import QciE.
End QciF.
Module QciG.
Import Qat QcXH Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qcq QwH QaC QfJ QcQC Qb2 Qas QZ Qmm QU QZs QacN QbU QacH Qaa Qao QTX QaL QQ Qac Qbm Qlh QJ Qab Q58 Qdl QMu QY Qavh Qae Qba Qco Qvz.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YirW {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydu s child msg ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YaW s bs tx msg fence first owns ->Yaw s ->evaluate(Yxo,s)=(YdN false rv,t) ->exists gate ended,reached Yxo s YfL gate/\Yj t=Yj ended/\ evaluate(YfL,gate)=(YdN false rv,ended) /\ ((Yd7F gate ended gate false rv/\YaW gate bs tx msg fence first owns/\ YgD gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw gate/\account_snapshot s gate bs tx/\YLa s gate tx) \/exists end_arm key stop warmed fin,reached YfL gate YjU warmed/\ evaluate(YjU,warmed)=(None,fin) /\Yj end_arm=Yj fin/\ Ya warmed(strlit "daddr")key/\aligned 3 key/\w2n bs<=w2n key/\w2n key+24<=w2n stop/\ YaW warmed bs tx msg fence first(Yaj owns key stop) /\ YgD warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yaw warmed/\account_snapshot s warmed bs tx/\YLa s warmed tx/\Yd7F gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(YLf _ _ _ _ msg rv(proj1 M) (reached_root _ s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(Ycc s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya3 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya3(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YBr s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yao gate msg 152 first).
{ change(Yao(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydu gate child msg).
{ change(Ydu(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaW gate bs tx msg fence first owns)by(change(YaW(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(YIv gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)as[(_&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog(conj Live(conj(Yd5 s s gate bs tx Frame(Yjh s bs tx))_))))).
intros b len x _ _ _ _;change(memory(Yj gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbJ _ _ _ _ At)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeDb gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yao copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YMs gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yn in H;rewrite Ptr in H;injection H as<-;lia. }
assert(Linked:Yaw copied).
{ refine(Y8v gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Gate Gc hp stop Ptr Top ltac:(lia)Domain Byte _ Live).
intros x a X _ L;unfold Yn in X;rewrite Ptr in X;injection X as<-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yao copied child 168 first).
{ split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
destruct(YiZv copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yaj owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) (YsX hp stop owns Al Room)Linked Tail)as(warmed&fin&Site&Finish&Last&Addr&Tables&Before&Good&Snap&Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(Ycg s gate copied bs tx(Yd5 s s gate bs tx Frame(Yjh s bs tx))_).
refine(YiZs gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Gate Ptr _ Domain Byte(fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:YLa s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold YC in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd))_)).
change(memory(Yj gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last) (conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good(conj(Ycg s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End QciG.
