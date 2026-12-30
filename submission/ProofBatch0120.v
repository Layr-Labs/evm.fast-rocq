From Candidate Require Import ProofBatch0023 ProofBatch0052 ProofBatch0022 ProofBatch0000 ProofBatch0035 ProofBatch0004 ProofBatch0001 ProofBatch0030 ProofBatch0033 ProofBatch0065 ProofBatch0060 ProofBatch0061 ProofBatch0059 ProofBatch0042 ProofBatch0119 ProofBatch0014 ProofBatch0015 ProofBatch0013 ProofBatch0051 ProofBatch0087 ProofBatch0081 ProofBatch0009 ProofBatch0012 ProofBatch0041 ProofBatch0054 ProofBatch0055 ProofBatch0095 ProofBatch0057 ProofBatch0043 ProofBatch0047 ProofBatch0024 ProofBatch0018 ProofBatch0053 ProofBatch0046 ProofBatch0006 ProofBatch0045 ProofBatch0005 ProofBatch0026 ProofBatch0044 ProofBatch0038 ProofBatch0034 ProofBatch0037 ProofBatch0036 ProofBatch0049 ProofBatch0068 ProofBatch0072 ProofBatch0075 ProofBatch0076 ProofBatch0070 ProofBatch0106 ProofBatch0069 ProofBatch0039 ProofBatch0117 ProofBatch0062 ProofBatch0073 ProofBatch0077 ProofBatch0056 ProofBatch0071 ProofBatch0080 ProofBatch0089 ProofBatch0020 ProofBatch0016 ProofBatch0084 ProofBatch0082 ProofBatch0096 ProofBatch0093 ProofBatch0078 ProofBatch0100 ProofBatch0086 ProofBatch0114 ProofBatch0110 ProofBatch0083 ProofBatch0074 ProofBatch0058 ProofBatch0063 ProofBatch0066 ProofBatch0008 ProofBatch0064 ProofBatch0067 ProofBatch0011 ProofBatch0007 ProofBatch0085 ProofBatch0092 ProofBatch0027 ProofBatch0003 ProofBatch0097 ProofBatch0094 ProofBatch0028 ProofBatch0101 ProofBatch0091 ProofBatch0102 ProofBatch0090 ProofBatch0098 ProofBatch0099 ProofBatch0088 ProofBatch0019 ProofBatch0079 ProofBatch0113.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.

Module QaqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbL Ql7 QbR QT Qau Qan QZ Qaj QaL QbY QeP QQ Qsf QaDk Qqz Qab Qai QaTV Qaf QJ QOM Qaa QN Qa3 QG Qad QbpZ Qbj2 Qawu QqT Qbxm Qaxu Qam QSt QbpY Qae.
Open Scope N_scope.




Definition receipt_writers f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"htab_set";
"keccak256";"process_message_call";"recover_sender_with_chain_id"]).










Local Opaque evaluate Yi guestAst.
End QaqV.

Module QcK6.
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
Import QY QT QU Qea QmM QaIe QcD QZ QaL QaK6 QnD QQ Qab QJ QaWX Qmy Qh6 QaG QN Qaq Qar Qad Qa4 Qae.
Import Qch Qh3 Qaf Qam Qao Qax Qaa.
Import QzM Qbn Qck Qfy.
Open Scope N_scope.
Local Opaque evaluate Yi.




Definition edit_member {F}(en:state 64 F)x r:=
exists hp owns items,Yo en hp /\w2n hp<=w2n Yy /\
YcS en hp owns items /\List.In r items /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
exists b len,owns b len /\YA b len x.
End QcK6.

Module QcK7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QcT QY QT QU Qax Qak Qch Qdc QbD Qac Qaf Qao QJ QN Qam.
Import QhG.

Import Qbbc Qh3 Qbb QaT QaO QcK6.
Open Scope N_scope.
Local Abbreviation setter := (Yh guestFn_htab_set).

Definition Yizl(xs:list(exp 64)):bool:=
match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_ =>
(bool_decide(g=strlit "ts")&&(bool_decide(off=n2w 8)||bool_decide(off=n2w 24)))||
(bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))
|Var Local name::_=>bool_decide(name=strlit "t")
|_=>false end.
Definition YlUK(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>YJk f&&negb(Yizl xs)
|_=>false end.
Definition Yizm:=Eval vm_compute in call_closure 5000[](map edit_name[credit_balance;replace_balance;bump_nonce;clear_account]).
Definition Yds7 f:=existsb(fun k=>bool_decide(k=f))Yizm.


Local Opaque evaluate guestAst Yi.
End QcK7.

Module QcK8.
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
Import QY QT QU Qea QmM QaIe QcD QZ QaL QaK6 QnD QQ Qab QJ QaWX Qmy Qh6 QaG QN Qaq Qar Qad Qa4 Qae.
Import Qch Qh3 Qaf Qam Qao Qax Qaa.
Import Qbn Qck Qfy.
Import QcK6 QcK7 Qbm Qa9 QbX QaA QaT Qbb QaO Qb5 QbC Qbbc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition YfSB {F}(en:state 64 F)(x:word 64):=
exists bs pl rows n bo arr tx log builder,
((88<=w2n x /\w2n x+8<=w2n bs) \/ (w2n bo<=w2n x /\w2n x+8<=w2n bo+72)) /\
(YaV en bs pl rows n bo arr tx log builder \/
exists msg fence first,Yak en bs pl rows n bo arr tx log builder msg fence first).
End QcK8.

Module Qc6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qaz.
Import QCG QbR Qzu.
Local Transparent Yi.
End Qc6c.

Module QdFm.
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
Import QcT QaJd Qiw Qbb QT QU QcK8 QcK7 QaL QQ Qh3 Qab Qaf Qao QJ Qmy QN Qar Qa3 QaO QbpZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation setter:=(Yh guestFn_htab_set).




Definition YiWb {F}(s:state 64 F)x:=
forall en t rv,reached getter s setter en ->
evaluate(setter,en)=(Some(panSem.Return rv),t) ->YfSB en x.




Definition getter_sites {F} root(s:state 64 F)x:=
forall site u args body ls rt,lreach root s site u ->
YJ site(strlit "get_account")args ->
QJ.entry_call u(strlit "get_account")args body ls rt ->
YiWb(set_locals ls(dec_clock u))x.
End QdFm.

Module QdFn.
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
Import SourceSemantics.
Import Qiw QbR Qarn QT Qdq QcK8 QaL QeP QQ Qh3 Qc6c QCG Qab Qaf Qao QJ QdFm Qmy Qaa QN Qar Qa3 QG Qad QbpZ QbHm QqT Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Local Abbreviation check_body:=(Yh guestFn_check_transaction).

Definition YhZj {F}(s:state 64 F)x:=
forall en t rv,reached check_body s setter en ->
evaluate(setter,en)=(Some(panSem.Return rv),t) ->YfSB en x.







Definition check_sites {F}(v:state 64 F)x:=
forall site u args body ls rt,lreach YsE v site u ->
YJ site(strlit "check_transaction")args ->
QJ.entry_call u(strlit "check_transaction")args body ls rt ->
YhZj(set_locals ls(dec_clock u))x.
End QdFn.

Module QaqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiw QsU Ql7 QbR QU Qdq Qau Qan QZ Qaj QaL QiM QeP QQ QbZ Qat Qsf Qmq QDT Qqz Qab Qai Qaf Qvn Qao QJ QaqV QAm Q3a Qaa QN QRv Qih Qa3 QG Qad Qawu QqT QYt Qaxu Qam Qtm Qae.
Import QdFn QdZ QbpZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Example transaction_digit_check : Yave YuM=true.
Proof. vm_compute;reflexivity. Qed.








Definition YlVJ f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "process_message_call").
End QaqA.

Module Qc6d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Q7h Qci QbR QaFA Qkg QSN Qah Q4E Qau QX5 Qan Qbu Qaj QaN QiM QaaC QaM QQ Qdc Qsf Q5p Q3U Q7w QDT Qab Qai Qn0 Qaf Qvn Qc1 QJ Qag QaqA Q3a Qaa QN QRv Qih QG QOe Qad Qawu QYt Qam Qtm.
Open Scope N_scope.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").
Local Definition YeYe:=before_mark price(YdF false).
Local Definition YkAt:=Eval vm_compute in fwd_iter 22(Qdc.callees YeYe).
Local Definition recovery_member f:=List.existsb(fun g=>bool_decide(f=g))YkAt.
Lemma YgPN:
List.forallb(Qah.entry_ok(strlit "ws")recovery_member)(functions guestAst)=true /\
keeps_key(strlit "ws")recovery_member YeYe=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Theorem YgPx input ctxt s0 k pre m p lower world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
lower<=clock p ->caller_path price YfP p(YdF false)m ->
w2n YF<=w2n world ->Yho start world ->
FLOOKUP(globals p)(strlit "ws")=FLOOKUP(globals m)(strlit "ws") /\
forall alloc key,caller_path mark YB1 alloc(YdF false)m ->
Yo alloc key ->forall a,w2n world<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Fresh Cut Path SB Dig.
assert(Step:reached Yar pre(YdF false)m).
{ rewrite Ya02;eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct ProofBatch0076.Q5p.admission_prefix_checks as(First & Slots & Read).
destruct(Yzh mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YQm price YfP p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yc8S _ _(path_mapped _ _ _ _ M Ra)Edge
(fun hp=>Yc8N start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(YBr _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YaKN _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Ya1W post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfW _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory ProofBatch0076.Q5p.validation)by(intros f F;unfold ProofBatch0076.Q5p.validation in F;apply bool_decide_spec in F;subst;exact YcEW).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf6 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.

split.
- destruct(YfW _ _ _ _ _ Path)as(zDone & RunZ & Same).
rewrite <-(f_equal snd Same:globals zDone=globals p).
exact(Yao _ _(proj1 YgPN)(YeYe,m) (YN _ _(proj1 M)_ _ At)
(proj2 YgPN)_ zDone RunZ).
- intros al w ToAlloc Ptr x Low EndX.
pose proof(YY8 _ _ _ _ _ _ Head ToAlloc)as ->.
unfold Yo in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(YaxG start pre YuM Yar M Base(YGk _ _ D)
QaqA.transaction_digit_check eq_refl Root)as(digits & W & Bind & _).
destruct(YTw _ _ start pre lower ProofBatch0119.Qawu.transaction_output_observer M Base U P
Root ltac:(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(YaH _ _ _ _ Step);lia))
as(other & init & Bo & Init & Ptr0 & To).
destruct(YjYf start init Yaq M Base(YGk _ _ D)eq_refl Init)
as(ws & Stable & _).
rewrite(Stable _ _ To)in Bind;injection Bind as <-.
specialize(Dig ws W).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post).
lazymatch type of Rb with reached _ _ _ ?st =>
destruct(Yc6z start st post lower hp key x ws M Base U P Rb Run
ltac:(pose proof(YaH _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)EndX ltac:(lia)
(fun q v V=>Stable _ _(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Step
(Yn _ _ _ _ _ _ A(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)V))))))as(_ & Same)
end.
rewrite Same,Mem;reflexivity.
Qed.
End Qc6d.

Module Q0H.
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
Import QbX QPk Qas QY Qb7 QEz QpB Qan QZ QaM QQ QakZ QQ0 Qai Qn0 Qc1 QJ QZ3 QN QG QaO Qad Qeu Qam QaT QiK QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Definition Yd83 {F}(e:state 64 F):=
forall tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
forall h,Yo e h ->w2n tx+72<=w2n h.

Lemma Yhyb input ctxt s0 k first pre m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n YF<=w2n pl ->w2n ws+8<=w2n bs ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)pre ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
Yd83 e.
Proof.
intros D start U P At Fresh ToE Time Mf Catalog Receipt Seed Sp Low Initial Ptr Gap.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws(fun c=>c=ws)
D U P At Fresh ToE Time Mf Catalog Receipt Seed Sp(ex_intro _ ws eq_refl)ltac:(intros c ->;exact Low)
Initial Ptr Gap ws eq_refl)
as(tx & log & buf & dir & floor & key & storage & _ & _ & _ & _ & _ & _ & _ & _ & _ & Layout & _).
destruct Layout as((hp & os & fs & Hp & _ & _ & _ & Bound & _ & Ts & _) & _).
intros t Name h H;rewrite Ts in Name;injection Name as <-.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-;exact Bound.
Qed.

Lemma Yhx6 {F}(e site:state 64 F)bs tx:
Yaim e site ->Yd83 e ->
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
w2n YF<=w2n tx ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->Yau site ->
YbT e tx /\(forall h,Yo e h ->w2n tx+72<=w2n h).
Proof.
intros((hp & top & Ptr & _) & _ & _ & _ & Keys)Heap Mem Floor Bs Ts Links.
pose proof(proj1(Links bs tx Bs Ts))as Fields.
rewrite(Keys _(or_introl eq_refl))in Ts.
specialize(Heap tx Ts);split;[|exact Heap].
intros spec tab I Slot;apply(Fields spec tab I).
assert(Fit:record_offset spec+8<=72).
{ cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
specialize(Heap hp Ptr).
unfold Yj;rewrite(Mem hp _ Ptr);[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia..].
Qed.
End Q0H.

Module QK9.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdI QsJ QaMR QcD QJ7 Qp7 QaD Qu7 QrK QCH QaI Qa9 Qaoq QaG Qac0 Qar QaO Qbm QaT QrE.
Open Scope N_scope.

Lemma YfFj {F}(s:state 64 F)hp r:
Yay s hp r -> Yd5 s(Yv r) ->
Yaj s(Yv r)24(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)Zero.
destruct Shape as[(Lay & _)|(pos & next & (_ & root & live & tag & (Tree & _) & Range) & _)].
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _);exact Count.
- destruct Tree as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Alive & _) & _).
unfold Yd5 in Zero;rewrite Zero in Root;injection Root as <-.
pose proof(Range _ Alive)as B;change(0<0<w2n next)in B;lia.
Qed.

Lemma YeOv {F}(s:state 64 F)tx fresh address tab off:
List.Forall2(YaP s tx)tx_rows fresh ->
List.NoDup(map Yv fresh) ->
Yj s tx 32=Word address ->List.In off[16;48;64] ->Yj s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a /\record_offset a=off /\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)
|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];
repeat split;discriminate. }
destruct Row as(i & a & A & <- & Diff).
destruct(YCD _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v & V & (_ & Sv) & _).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Definition YyP {F}(s:state 64 F)tx log:=
Yte s tx log /\exists rn,FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbC /\
YrX s log(w2n rn)(fun tab _=>exists off,List.In off[16;48;64] /\Yaj s tx off tab).

Theorem Yh5R {F}(s:state 64 F)bs pl rows count bo arr tx log builder msg fence first:
YcR s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+YH<=w2n tx ->
Ybt s log ->storage_before s tx fence ->YyP s tx log ->
exists address,Ybs s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)[].
Proof.
intros Active Base LogBound(Journal & Cap) (address & _ & (_ & Addr) & EmptyRoot & Low & _)
(History & rn & Count & Limit & Targets).
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(Ybg s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yaj s tx 32(Yv outer))in Slot.
assert(address=Yv outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.

assert(Zero:Yaj s(Yv outer)24(n2w 0))
by exact(YfFj s hp outer(proj1(proj1 Group outer I))EmptyRoot).
assert(Address:w2n log+YH<=w2n(Yv outer))by lia.
destruct(YbqZ s hp outer(proj1(proj1 Group outer I))Zero)as(Row & Empty & Terminal).
assert(Dir:Ym1 s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }

assert(NotOuter:forall i,w2n i<w2n rn ->Yj s(YgA log i)0=Word(Yv outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite EqI in Cell;injection Cell as <-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(YeOv s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yv outer),[];split;[|apply Yb6u].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & Key & Old & Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y2c s hp _ _ Group)(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _);exact Gr.
- intros p(q & Bad & _);contradiction.
Qed.
End QK9.

Module QdFo.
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
Import Qci QaFA QY Qah QNj QEz QLt QX5 Qan QZ Qbu QaD QrK Qj8 QaM Qdc QQ0 Qn0 QK9 QNM Qa8 QN Qaq Qar QOe QaO Qad Qeu QaT.
Open Scope N_scope.

Local Definition warm_cut:=before_mark Yov Yeo.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdc.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma YhnG:
List.forallb(Qah.entry_ok journal_key warm_member)(functions guestAst)=true /\
keeps_key journal_key warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Lemma YlJY {F}(e site:state 64 F):
code e=Yi ->caller_path Yov Ydd site Yeo e ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key.
Proof.
intros C Path;destruct(YfW _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(Yao _ _(proj1 YhnG)(warm_cut,e)C(proj2 YhnG)_ t Run).
Qed.

Theorem YlKl {F}(e site:state 64 F)tx log:
code e=Yi ->caller_path Yov Ydd site Yeo e ->
Yaim e site ->YbT e tx ->w2n YF<=w2n log ->w2n log+YH<=w2n tx ->
(forall h,Yo e h ->
forall a,w2n YF<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
(forall h,Yo e h ->w2n tx+72<=w2n h) ->
YyP e tx log ->YyP site tx log.
Proof.
intros C Path((hp & top & Ptr & Last & Grow & Cap) & _ & D & B & _)Fields Low Below Keep Bound
(Old & n & Count & Room & Targets).
specialize(Bound hp Ptr);specialize(Keep hp Ptr).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite(YlJY e site C Path).
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgA log i)off=Yj e(YgA log i)off).
{ intros i off Lt Fit.
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YaCN e site tx log hp n top n Ptr Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(YAV e hp r b len T Seg)as(L & _ & H).
pose proof(Ytj e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yv r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YA in In;apply Keep;lia.
+ intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.

 
Lemma YlJX {F}(mid e site:state 64 F)tx log:
code e=Yi ->
caller_path YeW Yeo e(YdF false)mid ->
caller_path Yov Ydd site(YdF false)mid ->
Yaim e site ->
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
YbT e tx ->w2n YF<=w2n log ->w2n log+YH<=w2n tx ->
(forall h,Yo e h ->w2n tx+72<=w2n h) ->
YyP e tx log ->YyP site tx log.
Proof.
intros C ToE Path Frame Mem Fields Low Before Bound Old.
assert(First:first_before YeW Yov(YdF false)=Some Yeo)
by(vm_compute;reflexivity).
destruct(Yzh YeW Yov _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(YY8 _ _ _ _ _ _ Head ToE)as ->.
exact(YlKl e site tx log C Tail Frame Fields Low Before(fun h H a=>Mem h a H)Bound Old).
Qed.
End QdFo.

Module QLS.
Import Qaf Q0H.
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
Import Qkg QEz Qan QaD QaaC QaM QQ QQ0 Qn0 Qc1 QJ QK9 QdFo Qa8 QG Qad Qeu Qam.
Open Scope N_scope.

Definition Y7b {F}(start site e:state 64 F)lower :=
exists pre mid,reached QG.entry_call start Yar pre /\
evaluate(Qc1.fresh_tx_call,pre)=(None,mid) /\
caller_path YeW Yeo e(YdF false)mid /\
caller_path Yov Ydd site(YdF false)mid /\
lower<=clock e /\Yd83 e /\Yaim e site /\
(forall h x,Yo e h ->w2n YF<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
Definition Yhyd {F}(e:state 64 F)tx log :=
YbT e tx /\(forall h,Yo e h ->w2n tx+72<=w2n h) /\
YyP e tx log.

Lemma Yhye {F}(start site e:state 64 F)lower tx log:
mapped start ->Y7b start site e lower ->w2n YF<=w2n log ->w2n log+YH<=w2n tx ->
Yhyd e tx log ->YyP site tx log.
Proof.
intros M(pre & mid & Root & Fresh & ToE & Path & Time & _ & Fr & Keep)Low Before(Fields & Bound & Old).
assert(R:reached QG.entry_call start(YdF false)mid).
{ rewrite Ya02 in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
exact(YlJX mid e site tx log
(YN _ _(YN _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))
ToE Path Fr Keep Fields Low Before Bound Old).
Qed.
End QLS.

Module QbTR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qah Qax QaK QaU Qba Qnz Qbk Qaf QJ Qcn QN QG Qmd.
Import Qig Q6C QR6.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Lemma YbFT input ctxt s0 k sys ws kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals sys)Yd2=Some(ValWord kb) ->
Yba start ws /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws Key.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YdCu input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))Yec st _ sys Cs eq_refl From))in Key.
rewrite Named in Key;injection Key as <-;rewrite Other in Ws;injection Ws as <-;exact Room. }
destruct(Y3A input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.
End QbTR.

Module QgK.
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
Import QlV QcH QjB Qh0 Q8L QY QaK QuH Qcn QbTR QaR Qar QG QajU Qaq Qa6 Qaz QJ.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition YsB(bs tx msg:word 64)item :=
forall c k,YV item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\
YS tx 72 c k /\YS msg 176 c k.




 
Definition Ykh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
exists ws item,
YsB bs tx msg item /\Yb7 s ws bs /\YaA s ws item /\
YZ s bs tx msg fence first
(Yma ws item bs pl rows n bo arr tx log builder fence first).

Theorem YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yah bs tx /\ exists ws item,
w2n ws<=w2n bs /\Yba start ws /\
w2n kb+128<=w2n ws /\YsB bs tx msg item /\Yb7 s ws bs /\
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
(forall b len,YnD ws item b len ->YS b len bs 80).
Proof.
intros D start Site(ws & item & Loc & Placed & Cache & Group)Kb.
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(YbFT input ctxt s0 k s ws kb D Site Name Kb)as(Work & PW).
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(KeyLo & KeyHi).
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YnD ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YQV s top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
split;[exact(conj KeyLo KeyHi)|].
assert(Low:w2n ws<=w2n bs)by lia.
exists ws,item;refine(conj Low(conj Work(conj PW(conj Loc(conj Placed _))))).
split.
- refine(YNO s ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold YS;lia.
+ intros b len R;specialize(Band b len R);unfold YS;lia.
- intros b len R;specialize(Band b len R);unfold YS;lia.
Qed.
End QgK.

Module QdFp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QBH Qa2 QU QZ QbF QQ QEJ Qub QbSC QaR QN Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Yj7I {F}(s t:state 64 F)packet rv bs tx msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->
Ybd s ->w2n msg+176<=w2n packet ->
YZ s bs tx msg fence first owns ->
evaluate(Yua,s)=(Some(panSem.Return rv),t) ->
Yau s ->Yau t.
Proof.
intros Owned End M Out Empty AfterMsg Tables Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yua(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YUi ->scalar_field[]e).
{ intros d e I;cbn[YUi List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(YbLn YUi s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YUi List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite Yq in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(YaJh s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top
(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QdFp.

Module QaC8.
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
Import Qa2 QU QZ QQ Ql8 QEJ Qub QcP QaR QN Qad Qbo QcC QatL QalP.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YaQb {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YaR s bs tx msg fence first owns ->table_heap_frame s t hp stop ->
Yau s ->Yau t.
Proof.
intros Group[H P A Span B T D E Keep].
pose proof Group as(h & _ & _ & _ & Heap & _ & _ & _ & _ & _ & Msg & Bound & _).
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
exact(YaJh s t bs tx msg fence first hp stop owns hp 0
(YAW s bs tx msg fence first owns Group)
H P(proj1 Span)ltac:(lia) (or_intror eq_refl)B T D E(fun a Bound _=>Keep a Bound)).
Qed.

Theorem YgCN {F}(s t:state 64 F)packet rv bs tx msg fence first(owns:word 64->N->Prop)bytes:
owns packet bytes ->96<=bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
YZ s bs tx msg fence first owns ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
Yau s ->Yau t.
Proof.
intros Owned End M Out AfterMsg Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yku(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(YaJh s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top
(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QaC8.

Module QlJ.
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
Import QaB Qblo QT Qah Qau QR6 QaK QaU Qaj Qba Qef Qdo Qnz Qbk Qgt QbY QaM QQ Qab Qe7 Qc8 Qaf QJ Qfj QbG QbB Qaa Q6C QN QG Qc0 Qam Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yedz {F}(s:state 64 F):=exists bs key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yd2=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem Ylj8 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
Yedz t.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Yk2(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(Yfvu start u(Yk2(strlit "bs")80)M Base eq_refl A)as(ws & BaseW & AlW & _ & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact BaseW|];split;[exact AlW|];split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (YAa,mid)(proj1(YP _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.

Theorem Yjcm input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->Yedz st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ylj8 start _ _ _ M(Yad _ _ _ D)E Run).
Qed.

Theorem Yj5 input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->Yedz s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yjcm input ctxt s0 k st D Reach)as(bs & ws & BaseW & Al & B & W & Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact BaseW|];split;[exact Al|];split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))Yec st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QlJ.

Module QRi.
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
Import QPq Qah QaK QaU Qba Qnz Qjk Qbk Qcs Qc8 Qaf QJ Qaa QiO QN QG QhV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YfQP input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys p u ->Ya12 u YaD 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.

Lemma YDW {F}(s t:state 64 F)p:code s=Yi ->
reached Yz s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(Yam _ _(proj1 block_pointer_after_init)Yz s p t C
ltac:(vm_compute;reflexivity)Path)).
Qed.
End QRi.

Module QaPr.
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
Import list.
Import QaA Qcj QY QT QzQ QU Qdl FirstDirectRows Qt5 QAK QZ Qap QQ Qa6 Qgr Qat QaC Qac QbA Qmy QaG Qbwk QN Qaq Qar Qaz Qby QDy QaO Qad Qav.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Definition Yhcq(bs msg ptr:word 64):=
ptr=(msg+n2w 32)%w \/ (88<=w2n ptr /\w2n ptr+8<=w2n bs).

Lemma Yk5D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o spec tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall ptr,Yhcq bs msg ptr ->memory t ptr=memory s ptr.
Proof.
intros R Member Field M T K V Run ptr Protect.
destruct(YdUd s bs pl rows n bo arr tx log builder msg fence first
o spec tab R Member Field)as(hp & row & Hp & Hi & Address & Ready & Apart & Bounds).
subst tab.
pose proof R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct Protect as[->|[Low High]].
2:{ assert(Older:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Older)as(Lb & Sz & HiB).
refine(YjU s t hp row key value ret Ready Hp Hi M T K V Run(n2w 88)_ ptr Lb Sz HiB
(proj1(YeZ _ _)Apart _ _ Older)_).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:YA fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(YjU s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(YeZ _ _)Apart _ _ Own)Cell).
Qed.

Lemma Yfbr {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
forall ptr,Yhcq bs msg ptr ->memory t ptr=memory c ptr.
Proof.
intros M Fr Ev Sk Links Order Rx Run ptr Protect.
pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Rx as(h & _ & _ & _ & _ & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof Fr as(EvLo & EvHi & _);change scratchEnd with 2965299200 in EvHi.
change(w2n h<=scratchStart)in Hy.
destruct Order as(KL & KH).
assert(Lw:w2n(YE bs)+52<=w2n(ev+n2w 176)%w)
by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Lm:forall i,i<=176 ->w2n(YE bs)+52<=w2n(msg+n2w i)%w)
by(intros i I;rewrite Yq by(pose proof(w2n_lt first);lia);lia).
assert(Link:Y8(memory x1)ev 176=Y8(memory x1)msg 160).
{ change(memory x1)with(memory z1);unfold Y8;rewrite !U1 by(right;first[exact Lw|apply Lm;lia]);exact(proj2 Links). }
assert(Field:Yj e msg 160=Word tab)by exact(YabN x1 _ _ tab Slot Link).
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
pose proof(Yk5D e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)tab _ _ v2 Re warm160 Field Me T K V Run2 ptr Protect)as Keep.
unfold Yj in *;rewrite(f_equal memory Final:memory(YcP c u1(strlit "k"))=memory u2),Keep.
destruct Protect as[->|[Lo Hi]].
- exact(U1 _(or_intror(Lm 32 ltac:(lia)))).
- apply U1;left;lia.
Qed.




Lemma YhcX {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev v:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Yj t msg 32=Yj c msg 32.
Proof.
intros M Fr Ev Sk Links Order Rx Run.
exact(Yfbr c t bs pl rows n bo arr tx log builder msg fence first ev v M Fr Ev Sk Links Order Rx Run _(or_introl eq_refl)).
Qed.
End QaPr.

Module QaKL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB QGw Qatz QaMY QaBX QaCn QctD QcG1 QT Qa2 QsA FirstDirectRows Qt5 Qap Qij QeP QdN QQ Qa6 QlT Qbc Qsk Q0P Qab Qao QJ Qac Qag QaPr QaG QN Qa3 Qaz Qby Qeu Qae.
Import Q84 QaJU.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YaJN {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall u site args,lreach opcode h site u ->YJ site(strlit "warm_storage_key")args ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
YbB u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
exists c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d) /\
(forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,Ygi h bs addr ->Ygi x bs addr) /\site=Yof /\Yfe h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
set(P:=fun u:state 64 F=>(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\Yfe h u tx msg /\
YbB u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,Ygi h bs addr ->Ygi u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(Sl & E & R & Cu & K).
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Ygn h u z tx msg R(Ygl u z tx msg Eq))|].
split;[exact(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yhx u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj(Ygl h h tx msg eq_refl)(conj Ch(fun addr A=>A))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(Yoe u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(PrefixSlab:forall(u z:state 64 F),
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~YbQE ev ptr ->memory z ptr=memory u ptr) \/
YdA u z(w2n kb)32 \/YdA u z(w2n(YE bs))52) ->
forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior[S|[W|W]]ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Buff:forall q u f argv bdy ls rt z v,lreach opcode h q u ->YJ q f argv ->
prefix_call f=true ->QJ.entry_call u f argv bdy ls rt ->
evaluate(bdy,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->
P z /\(forall c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d ->
exists c' d',YcZ z bs pl rows n bo arr tx log builder msg fence first ev c' d')).
{ intros q u f argv bdy ls rt z v Visit Call Allowed En Run(Sl & E & R & Cu & K).
destruct(YIG h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(Ybjk u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu Gl D B)
as(Rz & _ & _ & Kz & Cz).
- destruct Eff as[S|W0];[left|now right].
intros ptr High;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split.
+ split;[exact(PrefixSlab u z Sl Eff)|].
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj(Ygn h u z tx msg R Rz)(conj Cz(fun addr A=>Kz addr(K addr A))))).
+ intros c d Lu.
assert(Tables:Yak z bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cz as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
exact(YcB9 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Calls:YlA opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as(Pu & c & d & Lu).
destruct(Buff q u f argv bdy ls rt z v Visit Call Allowed En Run Pu)as(Pz & Lz).
exact(MoveQ z(Yl z)eq_refl(conj Pz(Lz c d Lu))). }
split.
{ intros u site args At Here.
pose proof(Ya0o h u Q site args(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls At Here)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as((_ & E & _ & Cu & _) & L).
exact(conj E(conj Cu L)). }
assert(Whole:YlA opcode h P Y3Z).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- exact(Move z(Yl z)eq_refl(proj1(Buff q u f argv bdy ls rt z v Visit Call Prefix En Run Pu))).
- apply bool_decide_spec in Warm;subst f.
destruct Pu as(Sl & E & R & Cu & K).
pose proof(Ya0o h u Q q argv(proj1 M)(MoveQ h(Yl h)eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ(Yl u)u eq_refl Ready)as(_ & c & d & Rm & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(YdPN en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L Order
(YcD u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run)
as(Rz & _ & _ & Kz & Cz).
apply(Move z(Yl z)eq_refl).
split.
{ intros ptr Lo Hi;assert(LowPtr:88<=w2n ptr)by lia;rewrite <-(Sl ptr Lo Hi).
exact(Yfbr en z bs pl rows n bo arr tx log builder msg fence first ev v Mu Fr E(All q u Visit)
L Order(Yhy u en _ _ _ _ _ _ _ _ _ _ _ _ Rm eq_refl eq_refl eq_refl eq_refl)Run ptr
(or_intror(conj LowPtr Hi))). }
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ ProofBatch0096.QaMY.warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(Ygn h u z tx msg R(Ygn u en z tx msg(Ygl u en tx msg eq_refl)Rz))
(conj Cz _)).
intros addr A;exact(Kz addr(Yhx u en bs addr eq_refl(K addr A))). }
intros x site args At Here.
destruct(Yblf h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Whole At Here)as(End & Shape).
destruct(Move(Yl x)x eq_refl End)as(Sl & _ & Rx & Cx & Kx).
exact(conj Sl(conj Cx(conj Kx(conj Shape Rx)))).
Qed.

Theorem YeXq {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
(forall ptr,w2n kb+32<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,Ygi h bs addr ->Ygi x bs addr) /\site=Yof /\Yfe h x tx msg).
Proof.
intros M Links Ev Fr Kb K88 KB Order All Ch.
exact(proj2(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Ch)).
Qed.
End QaKL.

Module QaX2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QayB QJf QjB QaJU Qb9 Qatz QaMY QaBX QaCn QaCK QT Qa2 QsA Qt5 Qap Qij QeP QdN QQ Qa6 Qab Qao Qac QaKL Qh5 QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YgTE {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
Yb1 h(set_locals ls(dec_clock x))bs tx msg fence first.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache x site args ls Lex Here.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Yb1 h u bs tx msg fence first).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z E(Name & R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YeA h u z bs tx msg fence first R
(Ya1 u z bs tx msg fence first E)). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlA opcode h P Y3Z).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E & Ru).
apply(Move z(Yl z)eq_refl).
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIG h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E(All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
refine(YeA h u z bs tx msg fence first Ru _).
refine(YJG u z kb bs pl rows n bo arr tx log builder msg fence first
(Ru _(proj1 Links))Low Fit Order G D B _).
intros ptr Small A Z;destruct Eff as[S|[Early|Key]].
+ apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+ exact(Early ptr A).
+ exact(Key ptr Z).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ ProofBatch0096.QaMY.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(YcxL en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L Order
(YcD u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(YJG u e kb bs pl rows n bo arr tx log builder msg fence first
(Ru _(proj1 Links))Low Fit Order G D B(fun ptr _ _ Z=>W ptr Z))as PreE.
refine(YeA h u z bs tx msg fence first Ru _).
refine(YeA u e z bs tx msg fence first PreE _).
refine(YeA e t z bs tx msg fence first _
(Ya1 t z bs tx msg fence first Exit)).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY e bs tx msg fence first base X(PreE _(Ru _(proj1 Links)))RX)as Tables.
apply(Yd4 t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YaSE e t bs tx msg fence first d top _ _ rv Ow BsR TxR MsgR Me Tables
(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(Yblf h x P site args(proj1 M)(Move h(Yl h)eq_refl(conj Ev(fun _ A=>A)))Whole Lex Here)as(End & _).
exact(proj2(Move(Yl x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QaX2.

Module QbTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QhC Qb9 QctG QaOG QCE QaC7 QY QU Qp7 QaD QCH QBQ QQ Qac QaLc QEF QapY QBf Qar QaLe QaDn QCw Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem Ybjr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items in
mapped s ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\Yl en=Yl s /\mapped en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros R M Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(YgRf s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(Yl en));now rewrite Frame|].
split;[exact(YcK s en bs pl rows n bo arr tx prior log kb(Yv outer)builder msg fence first lo items Before After Frame Rs)|].
split;[unfold Ya;rewrite Loc by discriminate;exact Addr|].
split;[unfold Ya;rewrite Loc by discriminate;exact Key|].
split;[unfold Ya;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold YEU.
assert(J:YrX s log(w2n count)(Yvx s tx(Yv outer)registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _(conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals s);exact Count.
- exact(Ybay s en tx hp log kb outer registry Frame Live).
- change(YrX(Yl en)log(w2n count)(Yvx(Yl en)tx(Yv outer)registry));rewrite Frame;exact J.
- change(YwZ(Yl en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(Ykv(Yl en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(YUH(Yl en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.

Theorem Ykzg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret:
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros M R B L A Addr Key Table Pos Run.
destruct(Ybjr s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
assert(Keep:Yj fin msg 32=Yj en msg 32).
{ refine(proj1(proj2(Ye5S en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
Me Re Selected B L A Ad K T _ Update))).
destruct Pos as[Created|Pos];[left|now right].
exact(Yb2 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created). }
unfold Yj in *;rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
End QbTS.

Module Qc6e.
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
Import QhC QbzE Qb9 Qb4i QY QU Qp7 QaD QQ QbW QbTS QaR Qaq Qar QaDn QaO Qbm QaT Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem Ykzf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yawd,s)=(Some(panSem.Return ret),t) ->
YZ s bs tx msg fence first X ->
(forall q,List.In q items ->Yat X q) ->
forall base len watch,X base len ->w2n msg+176<=w2n base ->YA base len watch ->
memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Ybjr s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en & fin & hp & outer & registry & count & _ & Entry & Me & Re & Ad & K & T & Selected & Update & Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YcAQ en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
(Ya1 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ destruct RX as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _);right;lia. }
intro Miss.
destruct Selected as(_ & _ & _ & Live & _).
pose proof Live as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _) & _).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YbpU en bs tx msg fence first hp outer target
(Yb2 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya1 s en bs tx msg fence first Entry X RX)
as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _).
set(active:=(old++fresh)++warm)in *.
assert(Width:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qc6e.

Module Qck4.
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
Import QhC Qba7 QK8 Qb9 QCE QaC7 QT QU FirstDirectRows Qan Qp7 Qaj QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ QeR Qac Qc6e Qaa QaG QaR QN Qaq Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Definition Ycyd {F}(s:state 64 F)msg watch:=
exists bs pl rows n bo arr tx log builder fence first target kb X base len,
YZ s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\YA base len watch /\
Yak s bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
Ya s(strlit "addr")target /\Ya s(strlit "key")kb /\
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(Yh guestFn_get_account_optional)account ->
Yl account=Yl s ->Ya account(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,(forall q,List.In q items ->Yat X q) /\
Ybs after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem Yk8I input ctxt s0 k lower s t msg watch ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycyd s msg watch ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t watch=memory s watch.
Proof.
intros D start Visit U P(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb & X & base & len & RT & Own & High & Cell &
Tables & Sponge & B & L & Addr & Key & Route & Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Away & Ra).
pose proof(Yhy s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Both:Ykz account after bs tx msg fence first(fun _ _=>True) /\
(Yb4 en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yy<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YkJ account bs tx msg fence first target Ca
(YdD s account bs tx Entry Ix))as(Kp & Kb).
pose proof(Yb87(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split;[exact Pass|left].
apply(Yb2 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)).
exact(Yb2 account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split;[|right;exact Pos].
exact(YeMO(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Ta). }
destruct Both as(Pass & Pos).
destruct(Pass X(Ya1 s account _ _ _ _ _ Entry X RT))as(RaX & Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcK after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-(Keep base len watch Own I High Cell),<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(Ykzf en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X
Me Re B L Ad K Ox Pos Tail(Ya1 after en _ _ _ _ _ Frame X RaX)
Away base len watch Own High Cell).
Qed.
End Qck4.

Module Qalx.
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
Import QaA QY QT QX0 QU QZ QaD Qge QQ Qab QJ Qac Q81 Qjo Qie Qmy QaGw QaG QaR QN Qaq Qar QaO Qad Qbm QaT Qae.
Import Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns b len,YZ s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\YA b len addr.

 
Definition journal_word {F}(s:state 64 F)bs tx log msg fence first addr:=
exists owns b len,YZ s bs tx msg fence first owns /\
owns b len /\(w2n msg+176<=w2n b \/
(w2n(YE bs)+64<=w2n b /\YS log YH b len)) /\
YA b len addr.

Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YPn s t hp stop log ->
journal_word s bs tx log msg fence first addr ->
journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns & b & len & Rt & O & L & Cell).
pose proof(Yp6 s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YR bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(YU5 s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YA in Cell;apply W;[left;lia|].
destruct L as[L|(_ & [A|A])];lia.
Qed.

Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell)Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(Ybg s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(YjU s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(YeZ _ _)Apart _ _ Own)Cell).
- apply(Yu7 s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold YA,YS in *;lia.
Qed.

Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(YCk root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.

Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yayf root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End Qalx.

Module QbAb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaPr Qa4 Qap QaT Qgr.
Import QaA Qbe QahW Qbb QY QT QzQ QU QgM FirstDirectRows Qa21 QxC Qt5 QZ Qij QQ Qa6 Qab QjK Qh7 Qao QJ Qag Qk2 QxQ Qmy Qi8 Qbf QaG QN Qaq Qar Ql2 QtW Qa3 Qaz Qby QaO Qad Qfe Qbm Qae.
Import QaR Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Definition YaLS {F}(s:state 64 F)(watch:word 64):=
exists hp bs q,Yo s hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
Yj s bs 72=Word(Yv q) /\table_stride q=24 /\
(exists base len,88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
YA base len watch /\
Ynz base len(Yv q) (array_keys(table_arrays_at q)) (array_nodes(table_arrays_at q))
(array_order(table_arrays_at q)) (YcT(table_arrays_at q)) (table_stride q)) /\
Ybb s hp q.




Definition YaW0 {F}(s:state 64 F)bs tx msg fence first addr:=
exists owns base len,YZ s bs tx msg fence first owns /\
owns bs 80 /\owns base len /\YA base len addr.

Lemma YgYz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YaW0 s bs tx msg fence first(msg+n2w 32)%w.
Proof.
intros R;pose proof R as(hp & _ & _ & _ & _ & _ & _ & _ & _ & FM & MF & FH & _).
exists(YR bs pl rows n bo arr tx log builder fence first),fence,(w2n first-w2n fence).
split;[exact R|split;[left;left;left;auto|split;[right;auto|]]].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma Yky1 {F}(s t:state 64 F)bs tx msg fence first tab key value ret addr:
YaW0 s bs tx msg fence first addr ->
Yj s tx 24=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaLS t addr /\memory t addr=memory s addr.
Proof.
intros(owns & firstB & sizeB & (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Block & Region & AtAddr)
Slot M T K V Run.
destruct(Ybg _ _ _ _ YaC Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(Ybg _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(Yj s tx 24=Word(Yv r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(Yj s bs 72=Word(Yv q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yv r<>Yv q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & Clear).
destruct(Yoy s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
pose proof(YjU s t hp r key value ret Ready H Lim M T K V Run)as Keep.
destruct(Bounds _ _ Region)as(LoB & SzB & EndB).
split.
2:{ exact(Keep firstB sizeB addr LoB SzB EndB(proj1(YeZ _ _)Apart _ _ Region)AtAddr). }
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl : List.In(strlit "bs")Ywm));exact Bs|].
split.
- destruct(Bounds _ _ Block)as(A & B & C).
unfold Yj in *;rewrite(Keep bs 80 _ A B C(proj1(YeZ _ _)Apart bs 80 Block));[exact Field|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split].
{ exists firstB,sizeB;split;[exact LoB|split;[exact SzB|split;[lia|exact(conj AtAddr(proj1(YeZ _ _)Clear _ _ Region))]]]. }
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Ylh s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(Ycu s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(YeZ _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example receipt_mark_shapes:sget(Qh7.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qh7.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yc4u {F} {watch:word 64}(s t:state 64 F):
YaLS s watch ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YaLS t watch.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Region & Low & Width & Wide & Rep)Mem Gl D End.
exists hp,bs,q;unfold Yo,Yj in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|split;[exact Region|]]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ylh s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma Yff9 {F}(x z:state 64 F)bs tx msg fence first addr:
mapped x ->YaW0 x bs tx msg fence first addr ->
evaluate(YdxT,x)=(None,z) ->YaLS z addr /\memory z addr=memory x addr.
Proof.
intros M R Run.
pose proof R as(owns & base & len & RT & Block & Region & Cell).
pose proof RT as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(YaV6 x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qt5.YaHK)as ->.
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YaW0 en bs tx msg fence first addr).
{ exists owns,base,len;exact(conj(Ya1 x en bs tx msg fence first eq_refl owns RT)
(conj Block(conj Region Cell))). }
destruct(Yky1 en y bs tx msg fence first tab key value v addr
Re Slot M T K V Body)as(State & Keep).
split;[exact(Yc4u y(set_locals(locals x)y)State eq_refl eq_refl eq_refl eq_refl)|exact Keep].
Qed.

Lemma YeSj {F} {watch:word 64}(x z:state 64 F)v:
mapped x ->YaLS x watch ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros M(hp & bs & q & H & L & Bs & Cell & Str & (base & len & Lo & Sz & Top & Own & Clear) & Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(YbjZ _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(YaV6 x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qt5.YaHK)as ->.
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 receipt_mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _(proj2 receipt_mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:Ybb(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Ylh x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(YjU(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body base len _ Lo Sz Top Clear Own).
Qed.




Lemma Yky3 {F} {watch:word 64}(x y:state 64 F)p:
code x=Yi ->YaLS x watch ->Ylk(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=Yi /\YaLS y watch.
Proof.
intros C Ready Check Run.
pose proof(Yf6 _(YbP 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(Yc4u x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma YhEq {F} {watch:word 64}(x y:state 64 F)dst args:
code x=Yi ->YaLS x watch ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=Yi /\YaLS y watch.
Proof.
intros C Ready Run.
destruct(YqM _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(YbP 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(Yc4u x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma YlqK {F}(u y:state 64 F)addr p args:
code u=Yi ->YaLS u addr ->
lreach YAo u p y ->YJ p(strlit "record_pre_state_read")args ->
YaLS y addr.
Proof.
intros Cu U L Here;cbn[YAo Yfg Yh guestFn_get_storage body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(Yc4u u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply Yew in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply YnX;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YhEq _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(Yky3 _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YaD7 _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.
End QbAb.

Module QbuA.
Import QaA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Import QayB QaR Qb9 Qalx Qaq Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import QbXE Qt5 Qav Qaeo QaC.
Import ListNotations.


Import QaQ8 Qab Qbwk QJL Qdl Qae QxQ Qij QtW QAK FirstDirectRows Qap Qcj Qas.


Import Qag QaDt QaQ7 Qd1 Qis Qbe Qbr Qaa Qa2 QhJ.

Import QbAb QahW Qbgc QY QzQ Qac QZ Qbf QDy.
Definition YbmQ {F}(s:state 64 F)(watch:word 64):=
forall site x args b ls rt z v,
lreach Yfg s site x ->YJ site(strlit "ws_get_storage")args ->
QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Definition Yfki {F}(s:state 64 F)(msg:word 64):=YbmQ s(msg+n2w 32)%w.


Lemma storage_suffix_word {F}(s mid last:state 64 F)watch ret:
mapped s ->YaLS mid watch ->
YbmQ s watch ->lreach Yfg s YAo mid ->
evaluate(YAo,mid)=(Some(panSem.Return ret),last) ->
memory last watch=memory mid watch.
Proof.
intros M State World Reach Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>memory x watch=memory mid watch).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H;unfold P;rewrite(f_equal fst D:memory y=memory x);exact H. }
refine(YaAd YAo mid P Same Ydbh _ Mm storage_read_checked
_ last eq_refl Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow.
assert(Full:lreach Yfg s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(YcV _ _ _ _(proj1 M)Full)as C.
unfold Ydbh in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/Yfbf f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
unfold P in H|-*;rewrite <-H.
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:Yeu f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Writer as[->| ->];[|exact(World site x args b ls rt z v Full Here En Body)].
pose proof(YlqK mid x watch site args(proj1 Mm)State At Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Full))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
exact(YeSj(set_locals ls(dec_clock x))z v Mx
(Yc4u x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body).
Qed.

Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n(YE bs)+52<=w2n watch ->
(forall x,Yak x bs pl rows n bo arr tx log builder msg fence first ->
globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->
YdA s x(w2n(YE bs))52 ->YaW0 x bs tx msg fence first watch) ->
YbmQ s watch ->
evaluate(Yfg,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS _ s s t _ _ _ _ _ ret(lr0 _ _)Run)
as(b & ls & rt & v & z & last & En & Body & L & Post & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDB)as ->.
pose proof(Yhy s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YGJ(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M)Sk Order Rc Body)as Rz.
destruct(Yjn(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in *.
pose proof(Yhy z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YP _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid & Mark & End).
destruct(Yff9 x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State & Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World
(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_intror Above)).
Qed.

Theorem Yhcs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
Yfki s msg ->
evaluate(Yfg,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros M R Sk Order World Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w ret
M R Sk Order _ _ World Run).
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia.
- intros x Rx _ _ _ _;exact(YgYz x _ _ _ _ _ _ _ _ _ _ _ _ Rx).
Qed.

Theorem Yfbe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
216<=w2n bs ->packet_word s bs tx msg fence first watch ->
YbmQ s watch ->evaluate(Yfg,s)=(Some(panSem.Return ret),t) ->
memory t watch=memory s watch.
Proof.
intros M R Sk Order Floor(owns & base & len & RT & Own & High & Cell)World Run.
refine(storage_read_word s t bs pl rows n bo arr tx log builder msg fence first watch ret M R Sk Order _ _ World Run).
- destruct R as(hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
destruct Order;unfold YA in Cell;lia.
- intros x Rx G D B W.
pose proof(YJG s x(n2w 88)bs pl rows n bo arr tx log builder msg fence first R
(N.le_refl 88)Floor Order G D B(fun p _ _ H=>W p H)owns RT)as RTx.
set(base_regions:=YR bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/owns p n),base,len.
split;[exact(YhY x bs tx msg fence first base_regions owns Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
Qed.
End QbuA.

Module QSM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import QT Qah Qax QaK QaU Qba Qnz Qlj Qbk QN9 Qdj Qcs Qai QaAf Qaf QJ Qcn Qcm Qaa QiO QN QG Qmd QakR Qad Qae QAY QcX QhV.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YafL input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _
(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3z input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")Ynx root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yepq input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys root_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
Yo en base ->w2n hp<=w2n base<=w2n Yy ->
Yba start ws ->YbR en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,Yo last stop /\ w2n base<=w2n stop<=w2n Yy /\ YbR last stop ws item /\
(forall lo hi,YFu en ws hp lo hi ->YFu last ws hp lo hi) /\
YT7 start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit & Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)YaD=Some(ValWord nib)).
{ rewrite(YafL input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yhk root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (root_read,en)Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YT7 start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(YC4 en last addr ret Ce);[|exact Run].
exact(YDn input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YDK en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Yaou en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QSM.

Module Qb4v.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QcsQ QaKE QT QmM QSM Qax Qan QaK Qaj Qbi QQ Qab Qai QXN Qaf QfO QJ QaW Qcn Qac Qaa QN QG Qbzu Qanc QaAi QbaX Qad Qae QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YDd;eassumption]]. Qed.

Local Lemma storage_get_binding:Yck=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

 
Theorem Yeo8 input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yck before ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->
Yo before h ->w2n h<=w2n Yy ->YbR before h ws item ->
lower<=clock(snd(evaluate(Yck,before))) ->
reached Yck before Yvb cache ->
exists h',Yo cache h' /\YbR cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=Yi)by exact Cb.
unfold Yxk in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T1);
first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with
| Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(Yepq input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(Yv3 before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YP _ _ _ _ RootRun Me0)).
 
destruct(Ya5 _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with
| Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(YZc e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=Yi).
{ change(code(Yl u2)=Yi);change(code(Yl z2)=Yi);rewrite EqFr;exact Cu1. }
 
destruct(Ya5 _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Ye8J _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya5 _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya5 _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,Yo ?c _ /\_=>
assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);
exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(Yv3 z0 c stop ws item F0 Wz)]end.
- exfalso;unfold Yvb in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YaCA _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

Theorem YivD input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
YdXU start h -> YbVd h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Ye8N h en(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(Yn _ _ _ _ _ _ At Mark)as Site.
destruct(Yeo8 input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qb4v.

Module Qck5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QanT QaRM QT Qah Qb2F Qb4v Qau Qan QaK Qaj QaL Qs1 QQ Qcs Qab Qai QXN Qaf QfO QJ Qcn Qmy Qaa QiO QN Qaq Qar QG QaRL QaMP Qamo QbaX QaO5 QaQs QcG Qlf Qad Qae QcX QhV.
Import QdF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=Yck.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Local Example suffix_keeps_nibble : keeps_key YaD YsQ body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeps input ctxt s0 k sys s entry t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n YF<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\YA b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
YDG s regions ->reached body s Yxk entry ->
evaluate(Yxk,entry)=(Some(panSem.Return rv),t) ->lower<=clock(snd(evaluate(body,s))) ->
memory t a=memory entry a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b & n & Region & Cell & BL & Size & Top)Sites Enter Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(Ybo5 body s(Yij a(memory entry a))YbfZ 14 Yxk C _ ltac:(vm_compute;reflexivity)entry t rv Enter Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory entry a);change(memory en a=memory entry a)in Earlier;rewrite <-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(YwH _ _ _ _ Here)as Time.
unfold YbfZ in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Yda0 s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(Yo8 YaLs body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(YjU en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YeZ _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(YdaU start s en z cap a lower val M Base Root U P(YZB _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(YcCL en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ydbo start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ydbn start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(YcCM start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.

Theorem Yeo9 input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s hp ->w2n hp<=w2n Yy ->Yba start ws ->
YbR s hp ws item ->Yat X item ->
lower<=clock(snd(evaluate(Yck,s))) ->YDG s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YcUd start s X lower M(Yad _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yeo8 input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(Yv item);split;[pose proof(proj1 Work);change(w2n YF)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End Qck5.

Module QaBp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaRQ QahW QSM Qcr QxC Qan QaK QZ Qij Qai QXN Qaf Qao QJ QaW Qcn QbuA Qck5 Qaa QN Qaq Qar Qa3 QG QbaX Qad Qae QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Local Example world_unique:List.filter world_mark(subs Yfg)=[Yck].
Proof. vm_compute;reflexivity. Qed.

Definition Yb8f(msg b:word 64)(n:N):=b=msg /\n=176.
Definition YgOS {F}(start s:state 64 F)(msg:word 64):=
exists ws item hp,Yba start ws /\
Yo s hp /\w2n hp<=w2n Yy /\YbR s hp ws item /\
w2n ws<=w2n msg /\w2n msg+176<=w2n hp /\Yat(Yb8f msg)item.

Import QY QaQ8 Qbh5.

Definition Y6Z(base:word 64)(len:N)(b:word 64)(n:N):=b=base /\n=len.
Definition watched_cache {F}(start s:state 64 F)base len watch:=
YA base len watch /\24<=len /\
exists ws item hp,Yba start ws /\
Yo s hp /\w2n hp<=w2n Yy /\YbR s hp ws item /\
w2n ws<=w2n base /\w2n base+len<=w2n hp /\Yat(Y6Z base len)item.

Lemma YlLd {F}(start x:state 64 F)msg:YgOS start x msg ->
watched_cache start x msg 176(msg+n2w 32)%w.
Proof.
intros R;split;[|split;[lia|exact R]].
destruct R as(ws & item & hp & _ & _ & _ & _ & _ & Top & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yck x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->
QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Yck x Yxk(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell & Size & ws & item & hp & Work & H & Hi & Ready & Lo & Top & Apart).
pose proof Work as(Floor & _ & _ & nib & K & Nk).
pose proof(YafL input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Yck,x))))by exact(N.le_trans _ _ _ Cut(YaN _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
refine(Yeps input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Y6Z base len)
D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YF)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[lia|exact(conj Size Top)].
- exact(Yeo9 input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.




Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yck x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->watched_cache start x base len watch ->
evaluate(Yck,x)=(Some(panSem.Return val),t) ->
memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(YvS _ x x t _ _ _ _ _ val(lr0 _ _)Run)
as(b & ls & rt & v & z & last & En & Body & _ & End & ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.

Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
(forall x,lreach Yfg s Yck x ->watched_cache start x base len watch) ->
YbmQ s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Yck).
{ assert(In:List.In p(List.filter world_mark(subs Yfg))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YJ YZD]in Call|-*;try contradiction;
destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Here.
destruct Call as(_ & Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.
Theorem Yixb input ctxt s0 k lower sys s msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
(forall x,lreach Yfg s Yck x ->YgOS start x msg) ->
Yfki s msg.
Proof.
intros D start Sys At U P Cut Cache.
exact(dispatch_world_word input ctxt s0 k lower sys s msg 176(msg+n2w 32)%w D Sys At U P Cut
(fun x L=>YlLd _ _ _(Cache x L))).
Qed.
End QaBp.

Module Qck6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlb QT Qax Qct QfC Qf1 QXN Qao QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import SourceSemantics Parameters.
Import list.
Import QbwA QahW QjB QYI QcH QbuA QaBp QaK Qai QG Qcn Qar Qa6 Qby Qaz QY QQ Qaj Qab Qaa Qa3 QaG QdL.
Import ListNotations.

Theorem YfLL {F}(s en:state 64 F)hp:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
reached Yfg s Yck en ->
exists top,Yo en top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros C H Lim At.
assert(Check:excludes_site YlV Yl9 Yfg=true)by(vm_compute;reflexivity).
refine(Ym0 Yfg s(w2n hp)C _ Yd5U YfjQ
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))_ _ At eq_refl).
intros p u args R Here.
pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _ C Check R)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Import Qaq Qalx QaR QZ.
Import lemmas.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n base ->Yat(Y6Z base len)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YA base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->
YbmQ c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(Ybow c y ws item bs pl rows n bo arr tx log builder msg fence first
Yck[Var Local(strlit "addr");Var Local(strlit "key")]M Key
(Ya2J c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Ready).
destruct R as(H & _ & Lim & _ & _ & _ & Size & First & _).
destruct(YfLL c y hp(proj1 M)H Lim(Yac _ _ _ _ Inside))as(top & Ptr & Grow & Max).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.

Theorem YikI input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n msg ->Yat(Yb8f msg)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
Yj t msg 32=Yj c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & Key & _ & hp & o & f & w & R & _).
refine(Yhcs c t bs pl rows n bo arr tx log builder msg fence first v
M(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order _ Run).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache Sk Order _ ltac:(lia)_).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Theorem YikH input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n base ->Yat(Y6Z base len)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
216<=w2n bs ->YZ c bs tx msg fence first X ->
X base len ->w2n msg+176<=w2n base ->YA base len watch ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
refine(Yfbe c t bs pl rows n bo arr tx log builder msg fence first watch v M
(ex_intro _ hp(ex_intro _ o(ex_intro _ f(ex_intro _ w R))))Sk Order Floor _ _ Run).
- exists X,base,len;exact(conj RT(conj Own(conj High Cell))).
- destruct RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qck6.

Module Qb4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QJf QjB Qa24 QaWS Qbb QY QT QU QaK QZ Qaj QQ Qsk Q0P Qab Qai QJ Qcn QbAb QaBp Qaa QaG QN Qaq Qar QG Qad Qbm.
Import Q84 QbeG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Import Qb9 Qcm.
Lemma Yhrq {F}(s:state 64 F)bs tx msg fence first watch:
YaW0 s bs tx msg fence first watch ->YaLS s watch.
Proof.
intros(X & base & len & RT & _ & Own & Cell).
destruct RT as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
destruct(Ybg _ _ _ _ YaC Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
exists hp,bs,q;refine(conj H(conj Lim(conj Bs(conj Field(conj Str(conj _ Ready)))))).
destruct(Bounds _ _ Own)as(A & B & C).
exists base,len;exact(conj A(conj B(conj C(conj Cell(proj1(YeZ _ _)Clear _ _ Own))))).
Qed.

Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_storage_original)c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n base ->Yat(Y6Z base len)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YaW0 c bs tx msg fence first watch ->
YA base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YYe _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm(Yhx c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_ & _ & _ & hm & o & f & w & R & _).
assert(OwnM:YaW0 mark bs tx msg fence first watch).
{ destruct Own as(X & b & n0 & RT & Block & Region & Part).
exists X,b,n0;exact(conj(Ya1 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(YeSj mark marked value Mk
(Yhrq mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr & _ & Max & _).
assert(Hc:Yo c hm).
{ unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yhk(Yh guestFn_record_pre_state_read)mark marked(w2n hm)value
(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid & Hp & Span).
destruct(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as((hp & H & _ & Lim & _ & WC) & _ & _ & top & _ & _ & _ & (H1 & _ & _ & _ & _ & _ & Size & End & _) & _).
unfold Yo in H,H1;rewrite H in H1;injection H1 as <-.
assert(EqTop:hp=mid).
{ unfold Yo in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys
(Yn _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.

Theorem YjWx input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_storage_original)c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n msg ->Yat(Yb8f msg)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
Yj t msg 32=Yj c msg 32.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Key Addr Run.
pose proof Cache as(Live & Kg & Kg2 & hp & o & f & w & R & Ap).
assert(Rt:Yak c bs pl rows n bo arr tx log builder msg fence first).
{ exists hp,o,f,w;exact R. }
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb msg 176(msg+n2w 32)%w D Sys At U P Cut Work Low Sep Cache
(YgYz c _ _ _ _ _ _ _ _ _ _ _ _ Rt)_ ltac:(lia)_ Key Addr Run).
- destruct R as(_ & _ & _ & _ & _ & _ & Size & First & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;destruct R as(Ptr & _ & _ & _ & _ & _ & Size & First & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;lia.
Qed.

Import QaR.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_storage_original)c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n base ->Yat(Y6Z base len)item ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YZ c bs tx msg fence first X ->X base len ->YA base len watch ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->
memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_ & _ & _ & hp & o & f & w & R & _).
pose proof RT as(top & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Own)as(_ & Size & End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YR bs pl rows n bo arr tx log builder fence first).
assert(B:YZ c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(YhY c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-;exact End.
Qed.
End Qb4w.

Module QaaD.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import Qd6 Qbe Qci QagM QjN Qxl QeL Qke Qap Qbu QBF QFp Qbr Qqw QatO Qj9 Qsb QpV QaM QxX QQ Qab Qao QJ Qac Qag Qis QN Qa3 QRJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YEw(writers:funname->bool)f:=YcE f ||bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||writers f.
Definition create_checked writers:=Yj7 YaVH(YEw writers).
Definition YL5 f:=bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||
bool_decide(f=strlit "account_deployable").
Definition YXj f:=bool_decide(f=strlit "get_account").
Definition YNR f:=bool_decide(f=strlit "increment_nonce").
Example create_segments:
create_checked YXj(before_mark gc_m1 Yby)=true /\
create_checked(fun _=>false)YaBm=true /\
create_checked YL5(before_mark gc_m2 Ygs)=true /\
create_checked YNR gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition Ybqw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->YJ site f args ->
Yha q s(qbb o ev rec)site f args.

Lemma YaHz {F}(s t o:state 64 F)ev rec stmt r writers:
create_checked writers stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ybqw o ev rec stmt s writers ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(YoF o x y ev rec E)).

assert(Calls:forall site f args,YDL(YEw writers)f=true ->YJ site f args ->Yha stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply YsG;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YEw in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply YsG;exact(YTY stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply YsG;exact(YaAb stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;apply YsG;exact(Yau6 stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(Yawx stmt s Q(fun x y=>YoF o x y ev rec) (fun p=>YaVH p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(YoF o x z ev rec(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YaVH,YchN in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply Ya8C in Rc;subst q.
exact(Ybj2 x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _;reflexivity. }
subst r0;destruct Ix as(Bx & Px).
split;[exact(Yagp x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YaMD x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(Ybly x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

 
Lemma YfP4 {F}(en u last o:state 64 F)ev rec c a b ret writers:
create_checked writers a=true ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->
reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->Ybqw o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(YaHz u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(YaHz u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma YfP5 {F}(en u last o:state 64 F)ev rec c a b ex writers:
create_checked writers a=true ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->
reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->Ybqw o ev rec a s writers) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(YaHz u m o ev rec a None writers Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(YaHz u last o ev rec a _ writers Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

 

Definition YbFL {F}(o:state 64 F)ev rec(en:state 64 F):=
Ybqw o ev rec(before_mark gc_m1 Yby)en YXj /\
(forall s,reached Yby en gc_col s ->Ybqw o ev rec gc_col s YNR) /\
(forall s,reached Yby en Ygs s ->Ybqw o ev rec(before_mark gc_m2 Ygs)s YL5).

Lemma YgrF {F}(o:state 64 F)ev rec q s:Ybqw o ev rec q s(fun _=>false).
Proof. intros site f args H;discriminate H. Qed.

Theorem Ydsb {F}(en t o:state 64 F)ev rec ret:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->YbFL o ev rec en ->
qbb o ev rec en ->evaluate(Yby,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached Yby en YcN u /\qbb o ev rec u /\
evaluate(YcN,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1 & Wr & W2)Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(YgP _ _ _ _ C1 _ _ _ _ _(reached_root Yby en)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YaHz en pre o ev rec _ None YXj K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YoF o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfP4 en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>YgrF _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(YgC o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(YgP _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2 & last2 & Path2 & Site2 & _ & Bind2).
destruct(Yjy _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(YfW _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(YaHz m pre2 o ev rec _ None YL5 K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YoF o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfP4 en u2 last2 o ev rec _ _ _ _ YNR K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(YgC o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem YfP6 {F}(en t o:state 64 F)ev rec ex:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->YbFL o ev rec en ->
qbb o ev rec en ->evaluate(Yby,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached Yby en YcN u /\qbb o ev rec u /\
evaluate(YcN,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1 & Wr & W2)Ien Run.
destruct create_segments as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(YCt _ _ _ C1 Yby en en t _ ex(reached_root Yby en)Run)as[Pre|(u & last & Path & Site & Bind)].
{ left;exact(YaHz en t o ev rec _ _ YXj K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YaHz en pre o ev rec _ None YXj K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YoF o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfP5 en u last o ev rec _ _ _ _(fun _=>false)K2 Mu Fe Gap Site(fun s R=>YgrF _ _ _ _ _)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(YgC o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(YCt _ _ _ C2 Yby en m last _ ex SiteR Rest)as[Pre2|(u2 & last2 & Path2 & Site2 & Bind2)].
{ left;exact(YgC o last t ev rec Exit(YaHz m last o ev rec _ _ YL5 K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Yjy _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(YfW _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(YaHz m pre2 o ev rec _ None YL5 K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YoF o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfP5 en u2 last2 o ev rec _ _ _ _ YNR K4 Mu2 Fe Gap Site2 Wr Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(YgC o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
End QaaD.

Module QZO.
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
Import QoH QU QaK QbQ QQ Qbp QiU Qet QaaD Qj9 QEZ QaTM Qap Qb8 Qjf QJ Qac Qag QT QN QG Qsb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Theorem YcBz {F}(s t:state 64 F)ev rec op:
List.In op Yz4 ->
eval s Yan=Some(ValWord(n2w op)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->
(forall h,reached Yz s(Yh(Ytm op))h ->
Yl h=Yl s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(Yh(Ytm op),h)=(r,u) ->QaV.Yaf r ->qbb s ev rec u) ->
evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Byte Fetch M Fe Gap Sx Bf WW Call.
pose proof(Yis _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YavM s t ev rec(n2w op)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(o,t') ->
Yl z=Yl t' ->QaV.Yaf o ->Ydo s z ev rec /\Yik z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
pose proof(YgC s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(YgC s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YyM _ s(YaY s(n2w op))z op _ _ rv(YEX op Byte)(YEW op Byte)(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YyL _ s(YaY s(n2w op))z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.
End QZO.

Module Qc6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qaqw QaWQ QT QaaD Qfq Qb8 QFB Qy3 QEK QaK Qap QbQ QaiY QaD QaV Qnf Qj9 QQ Qa6 QfY QaG QN QZO Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Definition Yffp f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Lemma YlB9:create_checked Yffp(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YlCo {F}(h t o:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
qbb o ev rec h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YaHz h t o ev rec _ r Yffp YlB9 M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yffp in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank & Buf)En Body Flow.
pose proof(Ycz x ev rec(proj1 Bank))as Floor.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt rv kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(YBb o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At(Bank & Buf)En Body Flow.
pose proof(Ycz x ev rec(proj1 Bank))as Floor.
refine(YBb o x z ev rec Fr Gap _ _ Bank Buf).
+ exact(YaeK x z args b ls rt rv(YcV _ _ _ _(proj1 M)At)En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Floor Addr)).
Qed.

Theorem YlCa {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(YcBz s t ev rec 93 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycd s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
refine(YlCo h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r
Mh Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);
now rewrite G.
Qed.
End Qc6f.

Module Qazr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QlJ Qb8 QaK Qap QbQ Qaj QuH QGB QaD Qj9 Qc6f QQ Qab QJ QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yffn(s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)).

Theorem YhjI input ctxt s0 k(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yffn s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(YlCa s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site)Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)
Space Before After J Cap Sk Order Fetch Run).
Qed.
End Qazr.

Module QVO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QI4 QL4 QY Qel Qjf QeJ QaK QZ QaE QRg Qsg QhE QQ QbS Qbp Qx9 QcO QJ QN QG Qk5 Qr9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Import Qb8 QsG Qap Qa1 QaH Qay QeO QhH Qac Qca Qer Qd6 QaV.

Lemma Y4A {F}(a:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
let x:=(ev+n2w 112)%w in
Yls ev rec x /\Yen ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Sx x.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;right;lia. }
exact(conj Cls(conj Hd Cell)).
Qed.

Lemma Ylwz {F}(s t:state 64 F)ev rec op fuel:
YvU YcE fuel op=true ->
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Check Fetch M Fr Gap St Call.
destruct(Y4A s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold Yj;fold a.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;unfold YvU in Check.
destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(YZZ leaf en z ev rec fuel r a _ Check M Fr Gap Cls Live Run).
destruct r as[[| | | |rv|tag ex|evt]|];exact Good ||contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma Yhhd input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
(w2n op=53 \/exists c,w2n op=YED c) ->
eval a Yan=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->Yaw a ev rec ->evaluate(Yz,a)=(None,out) ->
Ydo a out ev rec /\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Test Fetch M N Sx Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
destruct(Y4A a ev rec Fe Gap Sx)as(Cls & Hd & Cell).
set(x:=(ev+n2w 112)%w)in *.
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w).
{ intros i I Diff E;apply(f_equal w2n)in E;unfold x in E.
destruct Fe as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:scratchStart<=w2n x).
{ destruct Fe as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Low;unfold x;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:Ydo a out ev rec /\memory out x=memory a x).
{ destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R & Fn).
exact(conj(Yamj input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)
(Ybu5 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YbDC input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))
Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(Yaj2 c a out ev rec Fetch M Fe Gap Sx Call)
(YbIR c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
exact Post.
Qed.
End QVO.

Module QUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qel Qfq Qb8 Qan QZ Qap Qhk QhE Qbp QaG QN Qk5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition Yahh {F}(s:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs.

Lemma Yky4 {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:
Yahh s msg ->YdG s bs pl rows n bo arr tx log builder other fence first ->
w2n YF<=w2n bs /\
exists p rs count b ar lg tag f j,YdG s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0 & p & rs & count & b & ar & t0 & lg & tag & f & j & R & Low)(T & Index).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & V & _).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & H & _).
rewrite G in B;injection B as <-;rewrite H in V;injection V as <-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.

Lemma YaJP {F}(s:state 64 F)msg:
Yahh s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first &
(hp & _ & _ & _ & _ & _ & Limit & _ & _ & _ & Fit & Top & _) & _).
change(w2n hp<=scratchStart)in Limit.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma YVx {F}(a:state 64 F)ev rec x v:
w2n x+8<=scratchStart ->Yaw a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_ & _ & _ & base & sp & cap & fp & top & B & _ & _ & _ & _ & Floor & _) & _).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;left;lia.
Qed.

Lemma YSY {F}(a:state 64 F)ev rec x:
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->w2n x+8<=scratchStart ->
Yls ev rec x /\Yen ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(Ycz a ev rec Live)as Floor.
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(YVx a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QUk.

Module QdFq.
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
Import QaA QbXZ QY QT QU QZ QaD QQ Qab QJ Qac Qjo Qie Qmy QaGw QCQ QaG QQ3 QN Qaq Qar QaO Qad QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Yhjh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros R Member Field M T Body.
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Field)as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab.
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Own:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:YA fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key & value & K & V & Run)|Run].
- exact(YjU s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(YeZ _ _)Apart _ _ Own)Cell).
- apply(Yu7 s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold YA,YS in *;lia.
Qed.

Lemma YlEb {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(YCk root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:Yak en bs pl rows n bo arr tx log builder msg fence first).
{ apply(YaRs s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(Yj(Yl t)msg 32=Yj s msg 32);rewrite End.
refine(eq_trans(Yhjh en last bs pl rows n bo arr tx log builder msg fence first spec tab v
In Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))_).
exact(proj1(YboF s en bs pl rows n bo arr tx log builder msg fence first hp stop
Layout In Ptr After Domain Byte Frame)).
Qed.

Lemma YlEa {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret
(Map:mapped start)
(Layout:Yak s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YH<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros Visit Run.
destruct(Yayf root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & _ & _ & _ & _ & _ & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z(msg+n2w 32)%w)Early).
- change(Yj(Yl t)msg 32=Yj s msg 32);rewrite End.
exact(eq_trans(Yhjh en last bs pl rows n bo arr tx log builder msg fence first spec tab v
Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))
(proj1(YboF s en bs pl rows n bo arr tx log builder msg fence first hp top
Layout Live Ptr After Dom Byte Frame))).
Qed.
End QdFq.

Module Qb4x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QxD QbL Qbe QaB Qa6V QaQ8 QdP QY QT Qro Qdl FirstDirectRows QGT Qqa Qt5 Qy3 QZ Qap QlZ Qij QaD QaV QQ Qa6 QeV Qat Qd7 QDh Qh7 Qao QJ QdFq QaG QN QtW Qa3 Qaz Qby QaO Qad Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qh7.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qh7.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qh7.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YjZ7 {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:
Yb5v u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj u msg 32.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->)Before After Hg En Run.
destruct(YaB0 u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(QtW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(Yhy u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawp)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(YlEb _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QGT.Yawn)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(YlEa _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
Theorem YlCj {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
Yj t msg 32=Yj u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(Yc9a e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:Yeu g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcG u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret & ->).
exact(YjZ7 u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
Definition Yjlr {F}(e:state 64 F)(msg:word 64):=
forall u t g args ret,
lreach Yzj e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj u msg 32.

Lemma YlCw {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->Yjlr e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
exact(YlCj e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
Theorem YlCv {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
Yj t msg 32=Yj e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(YlCw e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite <-Same.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest)as Keep.
unfold Yj in Keep;fold a in Keep;rewrite Keep.
destruct(Y6N _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[lia|].
change(w2n h+8*4<dimword 64);rewrite YD0 in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YlDO {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
Yj t msg 32=Yj y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YaEO h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(YcV _ _ _ _(proj1 M)L)as C.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
exact(YlCv _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End Qb4x.

Module QW4.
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
Import Parameters.
Import QTS Qd6 Qbe Qa1V Qxu QaVh Qaqw QaGx QaWQ QY QT QU QlJ QeO Qel Qfq Qb8 QFB Qy3 QEK QaK QZ Qap QFC Qaj QuH QGB QaD QaV QhE Qnf Qazr QQ Qa6 QEi Qbp Qab QaH QJ QfY Qac Qag QVO Qis QiU QN QEZ Qa3 QG Qay Qk5 Qaz Qby QhH Qae.
Import QUk Qb4x QaG.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

 
Lemma Yb9O {F} main(start a out:state 64 F)ev rec op addr name body:
(exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP Yi name=Some([], (body,One)) ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yen ev rec addr ->
(forall h y r,reached main start body h ->
Yl h=Yl a ->evaluate(body,h)=(r,y) ->Yaf r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.

Lemma YTS {F} main(start a out:state 64 F)ev rec op addr:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yen ev rec addr ->
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(Yz,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(Yb9O main start a out ev rec op addr _ _(YEX op Byte)(YEW op Byte)).
Qed.

Theorem Yd2D {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
scratchStart<=w2n rec ->Yaw h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
w2n kb+32<=w2n bs ->
Yls ev rec addr ->cellP h ev rec addr(memory h addr) ->
(w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by
(pose proof R as(p & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Size & End & _);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At Current En Body Flow.
exact(YBk _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs & VsArgs & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YMg x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(Words(msg+n2w 32)%w(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YIs x z ev rec Fr Gap
(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(YMg x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(YVx z ev rec _ _ LowWord Stack
(eq_trans(YlDO h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YhjM input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->
YG ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
(addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ycz s ev rec St)as Low.
assert(Cells:Yls ev rec addr /\Yen ev rec addr /\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(Y4A s ev rec Fr Gap St)|].
apply YSY;[exact Fr|exact Gap|exact St|].
change(w2n Yy)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear & Hand & Live).
refine(YTS _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycd s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaw h ev rec)by exact(Yei s h ev rec(f_equal(@Yx _)E)St).
rewrite <-(f_equal(@memory _ _)E:memory h=memory s).
refine(Yd2D h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem YlCA input ctxt s0 k(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->
YG ev ->w2n rec+104<=w2n ev ->Yffn s ev rec ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
exact(YhjM input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _
D Site Fetch Run St Fr Gap R Before After J Cap(or_introl eq_refl)).
Qed.
End QW4.

Module Qa9U.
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
Import Parameters.
Import SourceSemantics.

Import Base.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import Qbe Qxl QeL QT QaaD QZ Qap QaJ QaF QbV Qbr Qqw QatO Qj9 Qsb QxX QQ Qab Qao Qag Qis QN Qa3.
Import Qk5 QVO QTs Q3J Qam QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ycb6 f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
Definition refund96(p:prog 64):bool:=match p with panLang.Store a e=>YuS[96]a e |_=>false end.
Lemma store_checked:Yj7 refund96(YEw Ycb6)(Yh guestFn_op_sstore)=true.
Proof. vm_compute;reflexivity. Qed.

Import QUk QhE.

Definition Yd0m(ev addr:word 64):=addr=(ev+n2w 112)%w \/w2n addr+8<=scratchStart.

Lemma YhdF ev addr:
YG ev ->Yd0m ev addr ->forall i,i<=192 ->i<>112 ->addr<>(ev+n2w i)%w.
Proof.
intros(Floor & Top & _)W i B Ne Eq;change scratchEnd with 2965299200 in Top.
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct W as[->|Low].
- apply(f_equal(@w2n 64))in Eq;rewrite !E in Eq by lia;lia.
- rewrite Eq,E in Low by lia;lia.
Qed.

Lemma Ycyp {F}(x z o:state 64 F)ev rec a e r addr:
Yd0m ev addr ->YuS[96]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->qbb o ev rec z /\memory z addr=memory x addr.
Proof.
intros Watch Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
split.
2:{ apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
apply(YhdF ev addr Fe Watch);cbn in In;intuition lia. }
clear addr Watch.
apply(YcwU x z o ev rec Fe Gap(proj2(Ybi _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Definition Ycb3 {F}(o:state 64 F)ev rec addr(x:state 64 F):=
qbb o ev rec x /\memory x addr=memory o addr.

Lemma Ylon {F}(s t o:state 64 F)ev rec stmt r writers addr:
Yd0m ev addr ->Yj7 refund96(YEw writers)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s(Ycb3 o ev rec addr)site f args) ->
Ycb3 o ev rec addr s ->evaluate(stmt,s)=(r,t) ->YaU r ->Ycb3 o ev rec addr t.
Proof.
intros Watch Check M Fr Gap W Qs Run Flow.
set(Q:=Ycb3 o ev rec addr).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y)
by(intros x y Eq(B & Ptr);split;[exact(YoF o x y ev rec Eq B)|rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w).
{ intros i I;apply(YhdF ev addr Fr Watch);cbn in I;intuition lia. }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,YDL(YEw writers)f=true ->YJ site f args ->Yha stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply YsG;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YEw in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
split;[exact(YTY stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
assert(Keep:Yls ev rec addr /\cellP x ev rec addr(memory x addr)).
{ destruct Watch as[->|Low].
- destruct(Y4A x ev rec Fr Gap(proj1(proj1 Ix)))as(A & _ & Bx);exact(conj A Bx).
- destruct(YSY x ev rec addr Fr Gap(proj1(proj1 Ix))Low)as(A & _ & Bx);exact(conj A Bx). }
destruct Keep as(Clear & Sx).
exact(eq_trans(proj2(proj2(YBk _ s ev rec _ _ M Fr Gap Clear site f args Se Here x b ls rt r0 z At Sx En Body Fl)))Ptr).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
split;[exact(YaAb stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply YsG;intros x b ls rt r0 z At(Ix & Ptr)En Body Fl.
split;[exact(Yau6 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.YamB Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
rewrite <-Ptr;exact(YF7(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(Yawx stmt s Q Data(fun p=>refund96 p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
destruct(Ycyp x z o ev rec _ _ r0 addr Watch Sp Fr Gap(proj1 Ix)Body Fl)as(Qz & Ptr).
exact(conj Qz(eq_trans Ptr(proj2 Ix))).
Qed.

Definition Ydbw {F}(o:state 64 F)ev rec(x:state 64 F):=
qbb o ev rec x /\Yj x ev 112=Yj o ev 112.
End Qa9U.

Module QaTW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaIr QaA7 Qbh4 QaDt Qbgc QahW Qaqw QT Qa2 QaaD Qfq FirstDirectRows Qt5 Qap QFC QaiY Qij QaV Qnf Qj9 QdN QQ Qa6 QeV QhJ Qd7 QJ QN Qa3 Qaz Qby Qae.
Import Qab Qsb QZ QY Qbe Qd6 QaVh Qd1 Qis Qa1V Qk5 QVO Qag QbQ Qbr Qac Qao Qbv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition YawD f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").



Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YcWx f:=YcE f || arithmetic_reader 5 f || YawD f.
Lemma Ygj8:YeM Ysa YcWx(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yi35 {F}(origin s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
qbb origin ev rec s ->Yj s ev 112=Yj origin ev 112 ->
qbb origin ev rec t /\Yj t ev 112=Yj origin ev 112.
Proof.
intros Fr Gap G W Q Ptr;split;[exact(YBb origin s t ev rec Fr Gap G W(proj1 Q)(proj2 Q))|].
rewrite <-Ptr;unfold Yj;apply W.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition YdEB {F}(h x z:state 64 F):=
exists site f args body ls rt r,
YawD f=true /\lreach(Yh guestFn_op_sload)h site x /\YJ site f args /\
QJ.entry_call x f args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(r,z) /\Yaf r.

Theorem Yca8 {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->I x ->I y) ->
(forall site f args,YcE f=true ->YJ site f args ->
YcC(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x /\I x)site f args) ->
(forall x z,YdEB h x z ->qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(Q:=fun y:state 64 F=>qbb h ev rec y /\I y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq D By(B & Ptr);split;[exact(YoF h x y ev rec Eq B)|exact(Keep x y Eq D By Ptr)]).
assert(Lift:forall x z,YdEB h x z ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->
qbb h ev rec x ->I x ->Q z).
{ intros x z Call G H B W;exact(conj(YBb h x z ev rec Fr Gap G H(proj1 B)(proj2 B))(High x z Call B W G H)). }
refine(YZa(Yh guestFn_op_sload)h Q Move YcWx _ M Ygj8 r t(conj Live Init)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YcWx in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply YsG;exact(StackStep site f args Stack Here).
- intros x b ls rt o z At W(vs & VsArgs & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
pose proof Ch as Writer.
unfold YawD in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W & Saved)En Body Flow.
assert(Call:YdEB h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywn guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(Lift x z Call _ _ W Saved);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W & Saved)En Body Flow.
assert(Call:YdEB h x z)by(eexists site,_,args,b,ls,rt,o;exact(conj Writer(conj At(conj Here(conj En(conj Body Flow)))))).
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
refine(Lift x z Call _ _ W Saved);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+ destruct(YbQh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
refine(Lift x z Call _ _ W Saved).
-- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YbQ2(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
refine(Lift x z Call _ _ W Saved).
-- exact(YbM9(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YbzI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))
(YbwU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))H)Body).
Qed.

Theorem Yc9X {F}(I:state 64 F->Prop)(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x y,Yx y=Yx x ->I x ->I y) ->
(forall site f args,YcE f=true ->YJ site f args ->
YcC(Yh guestFn_op_sload)h(fun x=>qbb h ev rec x /\I x)site f args) ->
(forall x z,qbb h ev rec x ->I x ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr) ->I z) ->
I h ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
qbb h ev rec t /\I t.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Keep StackStep High Init Live Run Good.
exact(Yca8 I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames(fun x y Eq _ _=>Keep x y Eq)StackStep
(fun x z _=>High x z)Init Live Run Good).
Qed.

Theorem Yld8 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
qbb h ev rec t /\Yj t ev 112=Yj h ev 112.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
refine(Yc9X(fun x=>Yj x ev 112=Yj h ev 112)h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames _ _ _ eq_refl Live Run Good).
- intros x y Eq Ptr;unfold Yj;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr.
- intros site f args Stack Here x b ls rt o z At(W & Ptr)En Body Flow.
split;[exact(YTY _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(Y4A x ev rec Fr Gap(proj1(proj1 W)))as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(YBk _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x z W Ptr G H;exact(proj2(Yi35 h x z ev rec Fr Gap G H W Ptr)).
Qed.
End QaTW.

Module QaE8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import QTS QaKG Qaqw Qiw QoH QT QU QaTM Qjf Qfq Qb8 Qt5 QaK Qap QFC QbQ QaiY Qij QaV Qnf Qj9 Qsb QQ QbZ QeV Qbp Qd7 Qao QJ Qac QiU QN QEZ Qa3 Qaz Qby Qa9U.
Import QaTW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma sstore_route:exists n,YfR(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ydbu {F}(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w 85)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yab s ev ->
(forall h,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->mapped h ->qbb s ev rec h ->
forall u r,evaluate(Yh guestFn_op_sstore,h)=(r,u) ->QaV.Yaf r ->qbb s ev rec u) ->
evaluate(Yz,s)=(None,t) ->qbb s ev rec t.
Proof.
intros Fetch M Fe Gap Sx Bf WW Call.
pose proof(Yis _ s s t(n2w 85)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 85))(strlit "op")(n2w 85)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
unshelve epose proof(YavM s t ev rec(n2w 85)(fun _=>False)Fetch M Fe Gap _ Call)as Result.
2:{ destruct Result as[Ok|(_ & Bad & _)];[exact Ok|contradiction]. }
intros z r Run Fl;left.
assert(Done:forall h t' o,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(o,t') ->
Yl z=Yl t' ->QaV.Yaf o ->Ydo s z ev rec /\Yik z ev rec).
{ intros h t' o At En Exec End Flow.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
pose proof(YgC s s h ev rec En(conj(conj Sx(fun _ _=>eq_refl))Bf))as Init.
destruct(YgC s t' z ev rec End(WW h At En Mh Init t' o Exec Flow))as(B & P).
exact(conj B(conj(proj1(proj1 B))P)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YyM _ s(YaY s(n2w 85))z 85 _ _ rv sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YyL _ s(YaY s(n2w 85))z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
Qed.

Definition YbRu {F}(s h:state 64 F)ev rec lower:=
forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall k,List.In k QFC.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).


Import QZ.
Definition Yd0k {F}(s h:state 64 F)ev rec lower(watch:word 64):=
forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Theorem Yhdr {F}(s h t:state 64 F)ev rec kb bs lower r watch:
Yd0m ev watch ->w2n kb+32<=w2n watch ->w2n(YE bs)+52<=w2n watch ->
Yd0k s h ev rec lower watch ->
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbRu s h ev rec lower ->
Ycb3 s ev rec watch h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycb3 s ev rec watch t.
Proof.
intros Watch KLow SLow Extra M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(Ylon h t s ev rec _ r Ycb6 watch Watch store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Ycb6 in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W & Ptr)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywn guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|exact(eq_trans(Words watch(or_intror KLow))Ptr)].
refine(YBb s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W & Ptr)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
split;[|exact(eq_trans(Words watch(or_intror SLow))Ptr)].
refine(YBb s x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+ pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f Yah2)by(unfold Yah2;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G & Words).
split;[exact(YBb s x z ev rec Fr Gap G Words(proj1 W)(proj2 W))|].
exact(eq_trans(Extra site f args x b ls rt v z In At Here W En Body ltac:(lia))Ptr).
Qed.

Theorem Ylot {F}(s h t:state 64 F)ev rec kb bs lower r:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbRu s h ev rec lower ->
Ydbw s ev rec h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ydbw s ev rec t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
pose proof(Ycz h ev rec(proj1(proj1(proj1 Live))))as Floor.
assert(High:w2n rec<=w2n(ev+n2w 112)%w).
{ pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yhdr s h t ev rec kb bs lower r(ev+n2w 112)%w(or_introl eq_refl)
ltac:(lia)ltac:(lia)_ M Fr Gap Kb Fit Fits All Frames Live Run Good Time).
intros site f args x body ls rt v z In At Here Q En Body Bound.
exact(proj2(Frames site f args x body ls rt v z In At Here Q En Body Bound)_ High).
Qed.
End QaE8.

Module Q3k.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qan Qab.
Import Qdo Qats Qdq.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import alignment.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa02 Qa03 Qb4 QaD QeH Qaz Qht Qa6.
Import Qad QKS QlJ.
Theorem Yclo input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
exists bs kb,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) /\
w2n kb+32<=w2n Yy /\w2n(YE bs)+52<=w2n Yy.
Proof.
intros D start Site.
destruct(Yj5 input ctxt s0 k s D Site)as(bs & kb & Lo & Al & Bs & Wk & Space).
exists bs,kb;split;[exact Bs|];split;[exact Wk|].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(YBd start st M(Yad _ _ _ D)Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
destruct(Ygbf input ctxt s0 k st D Visit)as(bs2 & top & BB & Hp & High).
rewrite B in BB;injection BB as <-.
unfold Yo in Hp;rewrite Pt in Hp;injection Hp as <-.
lia.
Qed.
End Q3k.

Module QaBq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QlJ Qb8 QaK Qap QbQ Qaj QuH QGB QaD Qj9 Qc6f QQ Qab QJ QaG QN QG.
Import Qsb QW4 QVO Qfq QY QaV Qa9U.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QT QaE8 Q3k QRi QbZ Qaz Qaa Qac.

Definition Ydby lower(s:S)(ev rec:word 64):=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->YbRu s h ev rec lower.

Theorem Yhdq input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->Ydby lower s ev rec ->Ydbw s ev rec t.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yclo input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yaf r ->
Ydbw s ev rec z).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Ydbw s ev rec h).
{ split;[exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
unfold Yj;rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(Ylot s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(Ydbu s t ev rec Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y4A s ev rec Fr Gap St)as(_ & Hand & _).
refine(Yb9O Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _)Fetch Ms Fr Gap(Ycz s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(Y4A z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold Yj in Slot;now rewrite <-Slot.
Qed.
End QaBq.

Module QaX3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QaFS QcG4 QaKG Qah Qbwo Qa21 QFC Qj9 QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Definition YdZ3 f:=YaOj f ||gallow["get_account_optional";"get_pre_state_account_optional";"get_storage_original";"htab_has";"htab_new";"jset";"set_storage";"warm_storage_key"]f.
Lemma YlnU:List.forallb YdZ3 Yah2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylos:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
List.forallb(Qah.entry_ok k YdZ3)(functions guestAst))QFC.frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ylvt {F}(s x z:state 64 F)ev rec f args body ls rt v:
mapped x ->List.In f Yah2 ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall k,List.In k QFC.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M In Live En Run k K.
pose proof(proj1(List.forallb_forall _ _)Ylos k K)as Check.
apply orb_true_iff in Check as[E|Chk].
- apply bool_decide_spec in E;subst k.
destruct(proj1(proj2(proj1(proj1 Live))))as(base & cap & top & _ & _ & Ptr & _).
assert(W:List.In f YTW)by(exact(or_intror(or_intror In))).
rewrite Ptr;exact(YfkB x z top f args body ls rt v M W Ptr En Run).
- pose proof(proj1(List.forallb_forall _ _)YlnU f In)as A.
exact(Qah.Yao k YdZ3 Chk(body,set_locals ls(dec_clock x))(proj1 M)
(Qah.Yzm k YdZ3 Chk x f args body ls rt(proj1 M)En A)_ _ Run).
Qed.
End QaX3.

Module QaSG.
Import Qb9 QayB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaAD Qatz QaBX QaCn QT Qy3 Qap QeP QdN QQ Qa6 Qao Qac Qag Q39 QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YloW {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b site args:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
Yb1 h x bs tx msg fence first /\
exists c d,YcZ x bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros M Links Ev Fr Kb Lo Hi Order All At Here.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Yb1 h u bs tx msg fence first /\
exists c d,YcZ u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(Move:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(E & Pass & c & d & L).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[intros X R;exact(Ya1 u z _ _ _ _ _ Eq X(Pass X R))|exists c,d].
exact(Yoe u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L). }
assert(Initial:Q h)by(split;[exact Ev|split;[exact(fun _ R=>R)|now exists a,b]]).
assert(Calls:YlA opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E & Pass & c & d & Lu).
destruct(YIG h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Allowed En Run E(All q u Visit))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Move z(Yl z)eq_refl);split;[rewrite Gl;exact E|].
split.
{ intros X R.
refine(YJG u z kb bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu)Lo Hi Order Gl D B _ X(Pass X R)).
intros addr Low Clear KeyClear.
destruct Eff as[Stack|[Key|Sk]].
- apply Stack;intro Bad;pose proof(Yuj ev addr Fr Bad).
change scratchStart with(w2n Yy)in Low;lia.
- exact(Key addr Clear).
- exact(Sk addr KeyClear). }
refine(YcB9 u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr Lo Hi Order Lu _ D B Eff).
pose proof(QaAD.rfq_of bs pl rows n bo arr tx log builder msg fence first ev kb Lo Hi u(proj1 Lu))as R.
destruct Eff as[Stack|[Key|Sk]].
- refine(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B _)).
intros addr(Low & _);apply Stack;intro Bad;pose proof(Yuj ev addr Fr Bad);change scratchStart with(w2n Yy)in Low;lia.
- exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn u z _ _ _ _ _ _ _ _ _ _ _ _ _ R Gl D B(fun addr H=>Key addr(proj2 H)))).
- exact(Yatw u z bs pl rows n bo arr tx log builder msg fence first
(proj1 Lu)(proj1 Order)(proj2 Order)Gl D B Sk). }
exact(proj2(Move(Yl x)x eq_refl(Ya0o h x Q site args(proj1 M)
(Move h(Yl h)eq_refl Initial)Calls At Here))).
Qed.
End QaSG.

Module QaW8.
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
Import list.
Import QaA Qf8 QayB QK8 Qb9 QaCK QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qap QD8 QQ Qa6 Qgr Qat QXX QaC Qac QbA Qh5 QaG QN Qar Qaz Qby QDy QaO Qav.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma Ygza {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
216<=w2n bs ->mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Ykz c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yv b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
assert(Q:YbA1 b hp(YE bs)).
{ right;refine(YazE hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:Yb1 c e bs tx msg fence first).
{ refine(YJG c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YhT c e _ bs tx msg fence first(fun _ _=>True) (Yaxd c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YhT e u2 _ bs tx msg fence first(fun _ _=>True)_(YnN u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaSE e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field)Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(Yd4 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End QaW8.

Module Qsq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaKG QaDt QT QlJ QRi Qfq Qb8 FirstDirectRows Qt5 QaK Qap Qaj QuH QGB Qij Qj9 QaBq QdN QQ Qab Qao QJ Qac Qag Qaa QN Qa3 QG Qaz Qby QaX3 QaSG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import asm.
Import alignment.
Import Qb9 QK8 QaW8.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition Ywo lower(s:S)(ev rec:word 64):=
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site f args x body ls rt v z,List.In f(List.tl Yah2) ->
lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Import QaE8 QaPr QY.

Lemma Yfie input ctxt s0 k(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yaw s ev rec ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site args x body ls rt v z,
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
(Yb1 s x bs tx msg fence first /\
Ykz x z bs tx msg fence first(fun _ _=>True)) /\
Yj z msg 32=Yj x msg 32 /\(forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr).
Proof.
intros D start Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Vis))as Mx.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yoe s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u H;pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ H))as Path.
destruct(Ylm input ctxt s0 k s q u D Site Path)as(bl & Bh & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in Bh;injection Bh as <-;exact Sk. }
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
destruct(YloW h x bs pl rows n bo arr tx log builder msg fence first ev kb a b site args
Mh Rh ltac:(rewrite G;exact(proj1(proj1 Ex)))Fr ltac:(rewrite G;exact Key)
ltac:(change sourceBase with 2701131776 in Lo;lia)Space Order All Vis Here)as(Pass & c & d & R & Car & Links).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
split.
{ split.
- intros X R0;exact(Pass X(Ya1 s h _ _ _ _ _ E X R0)).
- assert(Base:216<=w2n bs)by(change sourceBase with 2701131776 in Lo;lia).
destruct(Yoe x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ev c d
eq_refl eq_refl eq_refl(conj R(conj Car Links)))as(_ & (fl & Rows) & _).
pose proof(Ygza(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first
ev fl c d v Base Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Rows Links Order R' Run)as Keep.
intros X R0;exact(Keep X(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X R0)). }
split.
- exact(YhcX(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr(proj1(proj1(proj1(proj1 Q)))) (All site x Vis)Links Order R' Run).
- intros addr Low.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' (proj1(proj1(proj1(proj1 Q))))Fr Links(All site x Vis)Order Run addr
(N.le_trans _ _ _(Ycz x ev rec(proj1(proj1 Q)))Low)).
Qed.

Theorem Yat1 input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yaw s ev rec ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ywo lower s ev rec ->Ydby lower s ev rec.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Vis))as Mx.
split;[exact(Ylvt s x z ev rec f args body ls rt v Mx In Q En Run)|].
destruct In as[<-|Other].
2:{ exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time). }
exact(proj2(proj2(Yfie input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
Qed.

Definition YdZ9 {F} lower(s:state 64 F)(ev rec watch:word 64):=
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site f args x body ls rt v z,List.In f(List.tl Yah2) ->
lreach opcode h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
memory z watch=memory x watch.

Definition YfbE {F} lower(s:state 64 F)(ev rec msg:word 64):=
YdZ9 lower s ev rec(msg+n2w 32)%w.

Theorem YloN input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yaw s ev rec ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YfbE lower s ev rec msg ->
forall h,reached Yz s opcode h ->Yl h=Yl s ->
Yd0k s h ev rec lower(msg+n2w 32)%w.
Proof.
intros D start Site Ex Fr L Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- exact(proj1(proj2(Yfie input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.

Import Qalx.
Theorem YloC input ctxt s0 k(s:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yaw s ev rec ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
packet_word s bs tx msg fence first watch ->YdZ9 lower s ev rec watch ->
forall h,reached Yz s opcode h ->Yl h=Yl s ->
Yd0k s h ev rec lower watch.
Proof.
intros D start Site Ex Fr L WordAt Memory h At E site f args x body ls rt v z In Vis Here Q En Run Time.
destruct In as[<-|Other].
- destruct(proj1(Yfie input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Ex Fr L h At E site args x body ls rt v z Vis Here Q En Run))as(Pass & Keep).
destruct WordAt as(X & base & len & RT & Own & High & Cell).
exact(proj2(Keep X(Pass X RT))base len watch Own I High Cell).
- exact(Memory h At E site f args x body ls rt v z Other Vis Here Q En Run Time).
Qed.
End Qsq.

Module QaUI.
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
Import Qcp Qbdr QhC Qb9 QaOH QVU QeR QaO QaT QaLU QGw QCE QaC7 QY QT QU FirstDirectRows Qan Qp7 Qaj QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qac QbTS Qaa QaG QKO QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Definition Yc4w {F}(s:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first target kb,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
Ya s(strlit "addr")target /\Ya s(strlit "key")kb /\
((Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))) /\
forall account after v,reached body s(Yh guestFn_get_account_optional)account ->
Yl account=Yl s ->Ya account(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->
exists prior address lo items,
Ybs after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem Yk8J input ctxt s0 k lower s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yc4w s msg ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Visit U P(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & target & kb &
Tables & Sponge & B & L & Addr & Key & Route & Post)Run Time.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
destruct(Post account after v At Entry Arg Read)as(prior & address & lo & items & Ra).
pose proof(Yhy s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
assert(Witness:forall x y rv,reached body s after_block_read x ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->
YFx bs pl rows n bo arr tx log builder msg fence first x y).
{
intros x y rv AtW Rm Wit.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(YwJ input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(Ybjx bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Both:Yfe account after tx msg /\
(Yb4 en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yy<=w2n target /\w2n target+20<=dimword 64))).
{ destruct Route as[(Created & Ix)|(Phase & Block & Pos)].
- pose proof(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YkJ account bs tx msg fence first target Ca
(YdD s account bs tx Entry Ix))as(Kp & Kb).
split.
+ refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first body s M
(fun z=>Yfe account z tx msg)_ _ _ _ account after target v At Ta Kp Kb Arg Read
(Ygl account account tx msg eq_refl))).
* intros x y _ E I;exact(Ygn account x y tx msg I(Ygl x y tx msg E)).
* intros x y addr R T Mx _ A Mark I.
exact(Ygn account x y tx msg I(YdlB x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl)(or_introl eq_refl)Mx A Mark)).
* intros x y addr rv R T Mx _ _ Mark I.
exact(Ygn account x y tx msg I(YbDA x y bs pl rows n bo arr tx log builder msg fence first rv R T Mx Mark)).
* intros x y rv Reach R Body I;destruct(Witness x y rv Reach R Body)as(T & Pass).
exact(conj T(Ygn account x y tx msg I Pass)).
+ left;refine(Yb2 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)_).
refine(Yb2 account after bs tx msg fence first target _ Ca).
exact(YaKe input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta).
- split;[|right;exact Pos].
exact(proj2(YdQt bs pl rows n bo arr tx log builder msg fence first body s M Witness
account after target v At Ta
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read)). }
destruct Both as(Pass & Pos).
pose proof(Ygn s account after tx msg(Ygl s account tx msg Entry)Pass)as Save.
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
pose proof(YcK after en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Frame Ra)as Re.
assert(Low:88<=w2n log)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof(Ykzg en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
Me Re B Low L Ad K Ox Pos Tail)as Keep.
destruct Save as(Saved & _);unfold Yj in *.
rewrite(f_equal memory Exit:memory t=memory fin),Keep,(f_equal memory Frame:memory en=memory after);exact Saved.
Qed.
End QaUI.

Module QavB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QjB QaKG QahW Qiw QY QT QU QaK QGB Qij Qj9 Qa6 Qsk Qai Qaf Qao QJ Qcn Qac Qck6 Qb4w QaBp Qaa QN Qar Qa3 QG Qsq.
Import Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import QaUI.

Definition YblA {F}(start c:state 64 F)msg(original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first,
Yba start ws /\w2n ws<=w2n msg /\Yat(Yb8f msg)item /\
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,Ygi c bs addr /\Ya c(strlit "addr")addr
else Yah bs tx.

Definition Yd0j {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site f args x body ls rt v z,List.In f(List.tl Yah2) ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->YblA start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->YblA start(set_locals ls(dec_clock x))msg false) /\
(f=strlit "set_storage" ->Yc4w(set_locals ls(dec_clock x))msg).

Theorem Yln9 input ctxt s0 k lower(s:S)ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,s))) ->
Yd0j start lower s ev rec msg ->YfbE lower s ev rec msg.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Enter.
pose proof(Yn _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(YcV _ _ _ _(YN _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & addr & Key & Addr).
exact(YjWx input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb
D Site Visit U P Cut Work Low Sep Cache Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Work & Low & Sep & Cache & Order).
destruct(Ylm input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(YikI input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb
D Site Visit U P Cut Work Low Sep Cache Sk Order Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yk8J input ctxt s0 k lower _ z msg v D
(Yn _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End QavB.

Module Qck7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QjB QaKG QahW Qiw QY QT QU QaK QGB Qij Qj9 Qa6 Qsk Qai Qaf Qao QJ Qcn Qac Qck6 Qb4w QaBp Qaa QN Qar Qa3 QG Qsq.
Import Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Import Qck4 QaR Qaq.

Definition packet_read_layout {F}(start c:state 64 F)msg watch(original:bool):=
exists ws item kb bs pl rows n bo arr tx log builder fence first X base len,
YZ c bs tx msg fence first X /\X base len /\YA base len watch /\
w2n msg+176<=w2n base /\216<=w2n bs /\
Yba start ws /\w2n ws<=w2n base /\Yat(Y6Z base len)item /\
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first /\
if original then exists addr,Ygi c bs addr /\Ya c(strlit "addr")addr
else Yah bs tx.

Definition Ygy6 {F}(start:state 64 F)lower(s:state 64 F)ev rec msg watch:=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site f args x body ls rt v z,List.In f(List.tl Yah2) ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch true) /\
(f=strlit "get_storage" ->packet_read_layout start(set_locals ls(dec_clock x))msg watch false) /\
(f=strlit "set_storage" ->Ycyd(set_locals ls(dec_clock x))msg watch).

Theorem Yj06 input ctxt s0 k lower(s:S)ev rec msg watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,s))) ->
Ygy6 start lower s ev rec msg watch ->YdZ9 lower s ev rec watch.
Proof.
intros D start Site U P Cut Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time)as(Old & Current & Write).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Enter.
pose proof(Yn _ _ _ _ _ _ At Enter)as Visit.
assert(Cs:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
pose proof(YcV _ _ _ _(YN _ _ Cs _ _ At)Lex)as C.
destruct In as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_storage_original")=Some
([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_storage_original,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Old eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & addr & Key & Addr).
exact(original_packet_word input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first addr v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Current eq_refl)as(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & X & base & len & RT & Own & Cell & High & Floor & Work & Low & Sep & Cache & Order).
destruct(Ylm input ctxt s0 k s _ _ D Site Visit)as(b & Hb & Sk).
pose proof Cache as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
rewrite Bs in Hb;injection Hb as <-.
exact(YikH input ctxt s0 k lower s _ z bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch
D Site Visit U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run).
- assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some
([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
exact(Yk8I input ctxt s0 k lower _ z msg watch v D
(Yn _ _ _ _ _ _ Site Visit)U P(Write eq_refl)Run Time).
Qed.
End Qck7.

Module QaHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaKG QT QaK Qj9 Qao QJ Qac Qck4 QavB Qck7 QaBp QaR QN Qaq Qar Qa3 Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import list.
Import ListNotations.
Definition Yafj {F}(c:state 64 F)msg watch:=
exists bs tx fence first X base len,
216<=w2n bs /\YZ c bs tx msg fence first X /\
X base len /\w2n msg+176<=w2n base /\YA base len watch /\
forall hp ws item,YbR c hp ws item ->Yat(Y6Z base len)item.

 
Lemma YgyY {F}(start c:state 64 F)msg original watch:
YblA start c msg original ->Yafj c msg watch ->
packet_read_layout start c msg watch original.
Proof.
intros(ws & item & kb & bs' & pl & rows & n & bo & arr & tx' & log & builder & f & i &
Work & Low & _ & Cache & Read)
(bs & tx & fence & first & X & base & len & Floor & RT & Own & High & Cell & Gap).
pose proof Cache as((hp & _ & _ & _ & _ & Ready) & _ & _ & top & _ & _ & _ &
(P & _ & _ & _ & TF & FM & MF & FH & B & T & _) & _).
pose proof RT as(h & os & fs & ws0 & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite Bs in B;injection B as <-.
rewrite Ts in T;injection T as <-.
unfold Yo in H,P;rewrite H in P;injection P as <-.
assert(R:YZ c bs tx msg f i X).
{ exists h,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,f,i,X,base,len.
assert(Lo:w2n ws<=w2n base)by lia.
exact(conj R(conj Own(conj Cell(conj High(conj Floor(conj Work(conj Lo
(conj(Gap hp ws item Ready)(conj Cache Read))))))))).
Qed.

Definition YeO7 {F}(s:state 64 F)lower ev rec msg watch:=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site f args x body ls rt v z,List.In f(List.tl Yah2) ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site f args ->qbb s ev rec x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(f=strlit "get_storage_original" \/f=strlit "get_storage" ->
Yafj(set_locals ls(dec_clock x))msg watch) /\
(f=strlit "set_storage" ->Ycyd(set_locals ls(dec_clock x))msg watch).

Lemma Yj1g {F}(start s:state 64 F)lower ev rec msg watch:
Yd0j start lower s ev rec msg ->YeO7 s lower ev rec msg watch ->
Ygy6 start lower s ev rec msg watch.
Proof.
intros Tables Sites h At E site f args x b ls rt v z In L Call Q En Run Time.
destruct(Tables h At E site f args x b ls rt v z In L Call Q En Run Time)as(Old & Current & _).
destruct(Sites h At E site f args x b ls rt v z In L Call Q En Run Time)as(Own & Write).
split;[|split;[|exact Write]].
- intro Is;exact(YgyY _ _ _ _ _(Old Is)(Own(or_introl Is))).
- intro Is;exact(YgyY _ _ _ _ _(Current Is)(Own(or_intror Is))).
Qed.
End QaHD.

Module Qarv.
Import Qatz QaBW.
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
Import QiD QcH QJf Qb9 QY QT QlJ QRi QaK Qaj QGB Qj9 Qeg QQ Qab Qao QJ Qac QbW QaKL QgK QaX2 QaHD Qck4 QeX QjA Qe0 Qaa QN Qaq Qar Qa3 QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Import ListNotations.

Definition YcoT {F}(s:state 64 F) (msg:word 64) (frames:list(word 64*word 64)) :=
forall ws item,YaA s ws item ->forall p r,List.In(p,r)frames ->
forall base len,Yef s p base len ->
forall d size,YV item d size ->w2n msg+176<=w2n d ->YS base len d size.

Theorem Ygyz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YlD bs pl rows n bo arr tx log builder msg fence first s ->
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first frames ->YcoT s msg frames ->
forall p r,List.In(p,r)frames ->forall base len,Yef s p base len ->
forall watch,YA base len watch ->
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site x args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
Yafj(set_locals ls(dec_clock x))msg watch.
Proof.
intros D start Sys(ev & rec & a & b & Fr & _ & _ & Stack & L)Head(X & RX & Bound)Clear
p r I base len Rel watch Cell h At E site x args ls Lex Here.
destruct(Bound p r I base len Rel)as(Own & High).
destruct(Yj5 input ctxt s0 k s D Sys)as(block & kb & Low & _ & BL & Key & Fit).
pose proof(proj1 L)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb))in Key.
change(2701131776<=w2n kb)in Low.
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Sys Head Key)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Hit.
destruct(Ylm input ctxt s0 k s q u D Sys Hit)as(bs0 & Hb & Sk).
rewrite(YDW s u _(proj1 Ms)Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
pose proof(YgTE h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args ls Lex Here X
(Ya1 s h bs tx msg fence first E X RX))as Rc.
assert(Min:216<=w2n bs)by lia.
exists bs,tx,fence,first,X,base,len;refine(conj Min(conj Rc(conj Own(conj High(conj Cell _))))).
destruct(YeXq h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
Mh Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Ch x site args Lex Here)as(_ & Cx & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)as Cc.
destruct(proj1 Cc)as(top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q(K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals c)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(Eq:q=cache).
{ refine(Ya6 c hp top q cache
(conj B'(conj V'(conj Str'(YJM _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(YJM _ _ _ _ _ _ T))))_).
change(Yj c ws 32=panSem.Word(Yv q))in Sl';congruence. }
subst q;intros u m d size(-> & ->)Hit;destruct(proj2(proj2(Loc d size Hit)))as[Above|Below].
- exact(Clear ws cache(proj1 Cache)p r I base len Rel d size Hit Above).
- right;lia.
Qed.

Definition Yj1R {F}(s:state 64 F)lower ev rec msg watch:=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Ycyd(set_locals ls(dec_clock x))msg watch.

Lemma YhdC {F}(s:state 64 F)lower ev rec msg watch:
(forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site x args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
Yafj(set_locals ls(dec_clock x))msg watch) ->
(forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall site args x body ls rt v z,lreach opcode h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(forall u ol,lreach opcode h Yof u ->Yafj(set_locals ol(dec_clock u))msg watch) ->
Yafj(set_locals ls(dec_clock x))msg watch) ->
Yj1R s lower ev rec msg watch ->
YeO7 s lower ev rec msg watch.
Proof.
intros Original Current Later h At Eq site f args x body ls rt v z Which Lex Here Frame En Run Low.
destruct Which as[<-|Rest].
- split;[intro;exact(Original h At Eq site x args ls Lex Here)|intro Bad;discriminate Bad].
- destruct Rest as[<-|[<-|[]]].
+ split;[|intro Bad;discriminate Bad].
intros _. apply(Current h At Eq site args x body ls rt v z Lex Here En Run Low).
intros u ol Visit;exact(Original h At Eq Yof u read_args ol Visit(conj eq_refl eq_refl)).
+ split;[intros[Bad|Bad];discriminate Bad|].
intros _;exact(Later h At Eq site args x body ls rt v z Lex Here Frame En Run Low).
Qed.
End Qarv.

Module QaH7.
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
Import extra.
Import QY QoZ QT Qep QU Qak QaE Qac QN Qam Qav QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yj73 {F}(s:state 64 F)child w:
Ya s(strlit "child")child ->
eval s(Cmp asm.Equal(Ykx 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
Yj s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(Ykx 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.Equal err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(Ym5 _ _ _ _(QU.Ybc s _ _(n2w 160)Kid)Read).
- injection Test as <-;discriminate B.
Qed.

Lemma YbLR {F}(mid ep:state 64 F)child:
code mid=Yi ->YD mid child ->Yj mid child 160=panSem.Word(n2w 0) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid.
Proof.
intros C Active Flag Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in *.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(m & Choose & End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.

rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of Choose with context[eval en ?test]=>
change test with(Cmp asm.NotEqual(Ya7(strlit "ev")160)(panLang.Const(n2w 0)))in Choose end.
cbn[eval]in Choose.
destruct(eval en(Ya7(strlit "ev")160))as[[[err]| | ]|]eqn:Read;try discriminate Choose.
pose proof(Ym5 _ _ _ _(Ydy en _ child 160 Active)Read)as E.
change(Yj mid child 160=panSem.Word err)in E;rewrite Flag in E;injection E as <-.
change(evaluate(panLang.Skip,en)=(None,m))in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity.
Qed.
End QaH7.

Module QMf.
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
Import QbT QaVo QakH QasA Qan3 QY QT QU QZ Qap Qbg QaE QaV QQ QsS Qab Qdp QJ QaW Qag QAv QcU Qaa QaR Qaq Qnt Qad Qbo QcC Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma YbLW {F}(x:state 64 F)bs tx msg fence first key:
YiV x bs tx msg fence first key ->
exists wide,YZ x bs tx msg fence first wide /\Yb5 20 wide key.
Proof.
intros(Al & wide & Tables & Held);exists wide;split;[exact Tables|].
destruct Tables as(hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits key 24 Held)as(_ & _ & Bound);pose proof(w2n_lt hp).
split;[lia|];intros a(j & J & ->);exists key,24;split;[exact Held|].
unfold Qaq.YA;rewrite(Ynn key 20 j)by lia.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(lia));pose proof(N.div_mod(w2n key+j)8 ltac:(lia)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(lia));lia.
Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
 
Definition YWk(x:state 64 F):=exists key(wide:word 64->N->Prop),
Ya x(strlit "addr")key /\
YZ x bs tx msg fence first wide /\Yb5 20 wide key.

Definition YD4(root:prog 64):=forall x fin hp len v,
reached root entry(Yh guestFn_set_code)x ->
YWk x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
reg x /\Yau x ->reg fin /\Yau fin.

Definition Yb6e child:=exists pm key,
Ya entry(strlit "child")child /\Ya entry(strlit "msg")pm /\
Yj entry pm 32=Word key /\w2n child+280<=w2n(pm+n2w 32)%w /\
YiV entry bs tx msg fence first key.

Theorem Yj7F(last:state 64 F)child r:
mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->
YD entry child ->YG child ->
(forall v,r=Some(panSem.Return v) ->Yb6e child) ->
YD4(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->reg entry /\Yau entry ->reg last /\Yau last.
Proof.
intros M Owned Room Active ChildPlaced Targets Publish Run Flow Time Init.
set(P:=fun s:state 64 F=>reg s /\Yau s).
assert(P0:P entry)by exact Init.
assert(Heap:forall s,P s ->exists h,Yo s h /\alignment.aligned 3 h /\w2n h<=w2n Yy).
{ intros s((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R & W);split;[exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
exact(YsY s t bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm & key & Ch & Ms & Cell & Above & Held).
destruct(Ya6E entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
destruct(Heap _ P0)as(hp & H & Al & Cap).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YaON c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(YXx entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(Yadd entry c x child _ Fee Gl High)as(_ & Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YWk x).
{ destruct(YbLW entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YEO entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaN _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(YgJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(conj Rx(YsY entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
apply(Move y last(YP _ _ _ _ Body(path_mapped _ _ _ _ M Hit)));[| | |exact Py].
+ rewrite <-Back;exact(f_equal(@Yx _)Close).
+ rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YcKU P child ChildPlaced Move Heap Transfer entry last err M(conj P0 Active)Run).
Qed.
End Registration.

Lemma YaQc {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)root p y:
reached root entry p y ->YD4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns root ->
YD4 y lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p.
Proof.
intros Path All x fin hp len v Hit.
exact(All x fin hp len v(Yn _ _ _ _ _ _ Path Hit)).
Qed.
End QMf.

Module QblT.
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
Import QCz Qd9.
Import Qa3 QDK QdP Qow QY Qao QN QT QU.
Import Qa23 QBT QaE Qac QJ.
Import extra.
Import Qb9 Qnt QMf.
Import QaH7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Lemma YeQP {F}(e u:state 64 F)q args rec kind child pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 16=panSem.Word kind ->YD e child ->
Yj e rec 40=panSem.Word pm ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "create_finish")args ->
kind=n2w 2 /\Yj e child 160=panSem.Word(n2w 0) /\Yl u=Yl e /\
args=[Var Local(strlit "msg");Var Local(strlit "child")] /\
Ya u(strlit "msg")pm /\Ya u(strlit "child")child.
Proof.
intros Cur Tag Active Field R Here.
destruct(decide(kind=n2w 2))as[Eq|Other].
2:{ exfalso;exact(Qa23.Ygo6 e u q args rec kind Cur Tag Other R Here). }
split;[exact Eq|].
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ pose proof(Yfo _ _ _ _ _ _ Rr Here)as I;vm_compute in I;contradiction. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.

change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YD in Active;rewrite Active in Ev0;injection Ev0 as <-.
lazymatch type of Ev3 with eval ?sn _=Some ?a =>
assert(T:a=ValWord pm)by(apply(YDy sn rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Br in Rb,Pb.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(k & Test2 & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
2:{ exfalso;pose proof(Yfo _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
split.
{ lazymatch type of Test2 with eval ?sn _=Some _=>
refine(Yj73 sn child k _ Test2 Br2);
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity end. }
adv Pa Ra Here.
destruct(YbJT _ _ _ _ Ra)as[(-> & ->)|(p & s & Step & Sub)].
- split;[reflexivity|split;[exact(eq_sym(proj2 Here))|]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- inversion Step;subst;exfalso;pose proof(Yfo _ _ _ _ _ _ Sub Here)as I;vm_compute in I;exact I.
Qed.

Definition YdLD {F}(e:state 64 F)bs tx msg fence first(child:word 64)rec:=
exists kind pm,Yj e rec 16=panSem.Word kind /\Yj e rec 40=panSem.Word pm /\
(kind=n2w 2 ->Yj e child 160=panSem.Word(n2w 0) ->exists key,Yj e pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\YiV e bs tx msg fence first key).

Theorem Ycvr {F}(e u:state 64 F)q args rec child bs tx msg fence first b ls rt:
code u=Yi ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->YD e child ->
YdLD e bs tx msg fence first child rec ->
lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "create_finish")args ->
QJ.entry_call u(strlit "create_finish")args b ls rt ->
let call:=set_locals ls(dec_clock u)in
YD call child /\Yb6e call bs tx msg fence first child.
Proof.
intros C Cur Active(kind & pm & Tag & Field & Held)R Here(vs & V & L & _)call.
destruct(YeQP e u q args rec kind child pm Cur Tag Active Field R Here)
as(Eq & Clean & Frame & -> & Message & Kid).
destruct(Held Eq Clean)as(key & Cell & Above & Own).
cbn[extra.OPT_MMAP eval]in V;rewrite Message,Kid in V;injection V as <-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
split;[change(YD(Yl u)child);rewrite Frame;exact Active|].
exists pm,key;split;[reflexivity|split;[reflexivity|]].
split;[change(Yj(Yl u)pm 32=panSem.Word key);rewrite Frame;exact Cell|].
split;[exact Above|].
exact(YqK e call bs tx msg fence first key
(Ya1 e call bs tx msg fence first Frame)Own).
Qed.
End QblT.

Module QauK.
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

Import QhC Qb9 Qpa QTz QdA QY Qep QiR QcW QZ Qap Qcc QaE Qac QaH7 QblT QN Qnt Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition Yag2 {F}(en:state 64 F)bs tx msg fence first:=
exists child rec parent,YD en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\YG child /\YG parent /\
YdLD en bs tx msg fence first child rec.

Definition YbLS {F}(pre:state 64 F)bs tx msg fence first:=
forall child rec parent prev pm rest,
YaK pre child rec((parent,prev)::rest) ->
Yiq pre rec parent prev(n2w 2)pm ->
Yj pre child 160=panSem.Word(n2w 0) ->
exists key,Yj pre pm 32=panSem.Word key /\
w2n child+280<=w2n(pm+n2w 32)%w /\YiV pre bs tx msg fence first key.

 
Lemma YaP9 {F}(start pre a ep en:state 64 F)bs tx msg fence first:
code a=Yi ->Yl a=Yl pre ->
YbL start pre ->YbLS pre bs tx msg fence first ->
evaluate(Qep.epilogue_call,a)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->
YjD a ep ->Yag2 en bs tx msg fence first.
Proof.
intros C Same Bank Held Run Test Entry Protected.
pose proof(Yn3 pre a en(Ymc pre a Same)
(Yn3 a ep en Protected(Ymc ep en Entry)))as Through.
destruct(YWR start pre ep en Bank Test Entry Through)
as(child & rec & parent & prev & kind & pm & rest & Chain & Link & _ & Fc & _ & _ & _ & Fp & _ & Act & Cur & Par & _ & Kind & Message).
exists child,rec,parent;refine(conj Act(conj Cur(conj Par(conj Fc(conj Fp _))))).
exists kind,pm;refine(conj Kind(conj Message _)).
intros Eq Clean;subst kind.
assert(Zero:Yj pre child 160=panSem.Word(n2w 0)).
{ unfold Yj in Clean;rewrite(proj1 Through)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YD a child)by(change(YD(Yl a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yj a child 160=panSem.Word(n2w 0))by(change(Yj(Yl a)child 160=panSem.Word(n2w 0));rewrite Same;exact Zero).
pose proof(eq_trans Entry(eq_trans(YbLR a ep child C A Z Run)Same))as Frame.
destruct(Held child rec parent prev pm rest Chain Link Zero)as(key & Cell & Above & Al & Own).
exists key;split;[exact(eq_trans(f_equal(fun z:state 64 F=>Yj z pm 32)Frame)Cell)|].
split;[exact Above|exact(YqK pre en bs tx msg fence first key
(Ya1 pre en bs tx msg fence first Frame)(conj Al Own))].
Qed.
End QauK.

Module Qlc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qkh QhC QaW0 QY Qgw Qia QZ Qa1 Qbj Qcc QaE QbE Qa5 QbS QauK QcY Qbh Qjp QnQ.
Import Qnt.
Open Scope N_scope.
Local Opaque evaluate.

Section Targets.
Context {F:Type}(bs tx msg fence first:word 64).
Local Abbreviation S:=(state 64 F).

Definition YakC(s:S)p r:=
Yj s r 16=panSem.Word(n2w 2) ->
forall pm,Yj s r 40=panSem.Word pm ->
exists key,Yj s pm 32=panSem.Word key /\
w2n(p:word 64)+280<=w2n(pm+n2w 32)%w /\Yb4 s bs tx msg fence first key.

Definition Ym4(s:S):=
forall ev rec tail,YaK s ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->YakC s p r.

Lemma YadN s:Ym4 s ->YbLS s bs tx msg fence first.
Proof.
intros Keys child rec parent prev pm rest Chain(_ & _ & Tag & Field)_.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key & Addr & Gap & Al & _ & Held).
exists key;exact(conj Addr(conj Gap(conj Al Held))).
Qed.

Lemma Yj8e(s:S):YmQ s ->Ym4 s.
Proof.
intros(e & r & E & R & Tag)ev rec tail(A & B & Ch).
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(Ylb _ e r _ Ch _(spill_root s e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as <- <-.
rewrite Tag in T;discriminate T.
Qed.

Lemma YdLH(s:S)ev rec tail:
YaK s ev rec tail ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YakC s p r) ->Ym4 s.
Proof.
intros(A & B & Chain)Good e r fs(E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma YeQX(s t:S)ev rec tail root stack:
nested_frames root stack((ev,rec)::tail) ->YdV s t ev rec ->
YeG s t bs tx msg fence first ->
forall p r,List.In(p,r)((ev,rec)::tail) ->YakC s p r ->YakC t p r.
Proof.
intros N Obs Pass p r I Old Tag pm Field.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
assert(Keep:forall i,List.In i YaWI ->Yj t r i=Yj s r i)
by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag,Field by(cbn;tauto).
destruct(Old Tag pm Field)as(key & Cell & Above & Held).
exists key;split;[|exact(conj Above(YQl s t bs tx msg fence first key Pass Held))].
unfold Yj;rewrite Obs;[exact Cell|].
pose proof(YbKv _ _ _ N ev rec(or_introl eq_refl)).
assert(High:w2n ev+280<=w2n(pm+n2w 32)%w).
{ destruct I as[E|J];[now injection E as <- <-|].
pose proof(proj1(Ylf _ _ _ _ _ N p r J)).
pose proof(YbKv _ _ _ N p r(or_intror J));lia. }
split;[now right|intro Eq];rewrite Eq in High.
rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma Yb6g(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->YeG s t bs tx msg fence first ->
Ym4 s ->Ym4 t.
Proof.
intros C N A R Obs Pass Old.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
apply(YdLH t ev rec tail(conj A(conj R(Yo4 s t ev rec _ _(proj2(proj2 C))Links Obs)))).
intros p r I;exact(YeQX s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.

Lemma Yj8b(s t:S)child top parent prev tail root stack:
YaK s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->
YaK t parent prev tail ->YdV s t parent prev ->
YeG s t bs tx msg fence first ->Ym4 s ->Ym4 t.
Proof.
intros C N Ct Obs Pass Old;apply(YdLH _ _ _ _ Ct).
intros p r I;exact(YeQX s t parent prev tail root stack N Obs Pass p r I(Old child top _ C p r(or_intror I))).
Qed.

Lemma Yj8c(s t:S)ev rec tail root stack child top:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YaK t child top((ev,rec)::tail) ->YdV s t ev rec ->
YeG s t bs tx msg fence first ->YakC t child top ->
Ym4 s ->Ym4 t.
Proof.
intros C N Ct Obs Pass New Old;apply(YdLH _ _ _ _ Ct).
intros p r[Eq|I];[injection Eq as <- <-;exact New|].
exact(YeQX s t ev rec tail root stack N Obs Pass p r I(Old ev rec tail C p r I)).
Qed.

 


End Targets.
End Qlc.

Module QiS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa1 Qbj QbE Qa5 QaQ Qcy QaH QJ Qac QN Qay QiH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
 
Inductive live_history {F}(Live:state 64 F->Prop)(s:state 64 F):state 64 F ->Prop:=
| Yb0H:live_history Live s(YcY s)
| history_next x y:live_history Live s x ->QbE.driver_prefix s x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Live x ->(Yal Yap y=true ->Live y) ->live_history Live s y.

Theorem YeyI {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,QbE.driver_prefix s pre /\live_history Live s pre /\Yal Yap pre=true /\x=dec_clock pre) ->reached driver s YU x ->evaluate(YU,x)=(None,y) ->
source_work YI YU x=Some j ->lower<=clock y ->Live x ->
Result y /\(Yal Yap y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaQ YI driver s)as(k & W).
destruct(YaDW s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->QbE.driver_prefix s u ->live_history Live s u ->reached driver s Ycc u ->Result u ->(Yal Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix History At Before More;[exact Before|].
destruct(YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBe _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' (ex_intro _ x(conj Prefix(conj History(conj On eq_refl))))Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|exact(history_next Live s x y History Prefix On Iter(More On)L)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(prefix_entry s) (Yb0H Live s) (YasN s));[exact(Rf s(YcY s)eq_refl R0)|intros _;exact(Lf s(YcY s)eq_refl L0)].
Qed.
End QiS.

Module QnF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgD QU QaK Qa1 QQ QaQ Qab QcO QJ QAv QcU Qic QN Qad Qbo QcC Qni.
Import QaCh QbE Qcy Qa5 Qbj Qox Qca QiT QaC Qcf Qaa Qaf Qac Qae Qap Qay QaH.
Import QiS.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Ydx(Live:state 64 F->Prop) (s a:state 64 F)lower:=exists pre,
QbE.driver_prefix s pre /\Yal Yap pre=true /\
lower+1<=clock pre /\Yl a=Yl pre /\live_history Live s pre.

Definition YYj(s:state 64 F)lower :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->Ydx L s a lower ->L a ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) /\
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a lower ->L a ->L b).

Lemma YadO a out hp:
mapped a ->owns packet bytes ->w2n msg+176<=w2n packet ->
memaddrs out=memaddrs a ->be out=be a ->Yo a hp ->
(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->G a ->G out.
Proof.
intros Ma Owned Room Dom Byte H Keys Words(Reg & Links).
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
+ refine(YgJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(YsY a out bs tx msg fence first owns hp hp(proj1 Reg)Frame Links).
Qed.

Theorem Ybih(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
L s ->YYj s lower ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Init(Finish & Other)Run Time.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
apply(YeyI L G s t rv lower Lf Gf Init(proj1 Init));[|exact Run|exact Time].
intros x y j(pre & Prefix & History & On0 & ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeF _ On0)as(w & _ & _ & Pos);lia. }
destruct(Ya5x driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(Origin:Ydx L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact Z]].
+ intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(Ya2(dec_clock pre))pc)in *.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Origin:Ydx L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Yer a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YEK a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
split;[exact(YadO a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End QnF.

Module QaLq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QzZ Qkh QaVm QIQ Q0F QhC QciY QFO Qb9 QaIQ QdA QY Qgw Qia Qcc QaE QbS Qkv QJ Qac Qlc Qbh Qjp.
Import Qnt.
Open Scope N_scope.
Local Opaque evaluate.

Lemma Yaxi {F}(s t:state 64 F)bs tx msg fence first:
Yl t=Yl s ->Ym4 bs tx msg fence first s ->Ym4 bs tx msg fence first t.
Proof.
intros Frame Keep ev rec tail(A & B & Ch)p r I Tag pm Field.
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals t=globals s)in A,B.
pose proof(Yim t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold Yj in Tag,Field;rewrite Mem in Tag,Field.
destruct(Keep ev rec tail(conj A(conj B Sp))p r I Tag pm Field)as(key & Cell & Gap & Held).
exists key;split;[unfold Yj;now rewrite Mem|].
exact(conj Gap(Yb2 s t bs tx msg fence first key
(Ya1 s t bs tx msg fence first Frame)Held)).
Qed.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs tx msg fence first:word 64).
Local Abbreviation Keys:=(Ym4 bs tx msg fence first).










Lemma Yj8d(start s t:S)child top parent prev tail:
YbL start s ->YaK s child top((parent,prev)::tail) ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s t parent prev ->YeG s t bs tx msg fence first ->
Keys s ->Keys t.
Proof.
intros(ev & r & fs & root & stack & Ex & N & Spill & _)Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Pass Old.
refine(Yj8b bs tx msg fence first s t child top parent prev tail root stack0 Chain Sub _ Obs Pass Old).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(Yo4 s t parent prev _ _ More(proj1(Ypi _ _ _ _ _ Sub))Obs).
Qed.



End Switch.
End QaLq.

Module QaFU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfm Qqu QdA Qk7 Qa1 Qbj QbQ QbE Qa5 QaQ Qcy Qai QaH Qq5 Qe6 Qfg Qeo QJ Qlc Qcx QN QpU QG Qay.
Import QiS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YeQZ {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
YbL start y /\Ym4 bs tx msg fence first y.

Definition YeQN {F}(start head:state 64 F)cut bs tx msg fence first(Live I:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->I x ->I y.
End QaFU.

Module QbHn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QDb Qafh QuP BBPc QdA Qau Qjf Qfq Qb8 Qa1 Qbj Qca Qaj Qc6 QbE Qa5 QQ QaQ QbS QsS Qab Qkv Qai QcL QaH QcO Qzr QJ QaFU Qlc QaLq Qaa QN QG Qay QahY Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem Yj7A {F}(start s t:state 64 F)bs tx msg fence first hp j:
mapped s ->YbL start s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->
Ym4 bs tx msg fence first s ->
Ym4 bs tx msg fence first t \/YabV s t j.
Proof.
intros M(ev & rec & tail & root & stack & Live & Nest & Spill & _)H Max Run W Old.
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(pc & u & b & k & Pc & Fetch & Call & Grade & End & Cost)].
{ right;now left. }
destruct(Ypr(w2n b))eqn:Cb;[left|right;right;exists pc,b;auto].
set(en:=Ybj(Ya2 s)pc)in *.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec Live)as Low.
pose proof(Yei s en ev rec eq_refl Live)as Entry.
destruct(YaVk en u ev rec hp(w2n b)Cb Fetch M Fr Low Gap H Max Entry Call)as(Next & Obs).
destruct(YEK en u ev rec hp b(or_introl(YaTp b Cb))Fetch M Fr Low Gap(proj1 Entry)H Max Call)
as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
pose proof(proj1 Next)as(Et & Ct & _).
pose proof(proj1 Entry)as(E & C & _).
refine(Yaxi u t bs tx msg fence first End _).
refine(Yb6g bs tx msg fence first en u ev rec tail root stack
(conj E(conj C(Yim s en ev rec _ eq_refl Spill)))Nest Et Ct Obs _
(Yaxi s en bs tx msg fence first eq_refl Old)).
intros owns R;exists owns;split;[|auto].
pose proof R as(h & os & fs & ws & Ptr & Al & _).
assert(He:Yo en hp)by exact H.
unfold Yo in Ptr,He;rewrite He in Ptr;injection Ptr as <-.
refine(YEO en u bs tx msg fence first hp hp owns R H _ Al
(conj(N.le_refl _)Max)_ _ D Be Keep).
- unfold Yo;rewrite Keys;[exact He|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.

Definition YgCR {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
YabV(dec_clock x)y j ->
YbL start y /\Ym4 bs tx msg fence first y.

Theorem Yj8q input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
YgCR start head lower bs tx msg fence first Inv ->
YeQZ start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(classic(YabV(dec_clock x)y j))as[Rest|Placed].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
split.
- refine(Yeca input ctxt s0 k lower head x y j D U P At Past On Run Cut Bank W _ _).
+ intros pc u op a Pc Site Body End Fetch _ Miss Live.
assert(Check:Ypr(w2n op)=true).
{ destruct(Ypr _)eqn:E;[reflexivity|exfalso;apply Placed;right;exists pc,op;auto]. }
assert(Ex:w2n op=231 \/w2n op=232).
{ apply(YfWC op Check);intros[Test|Range];apply Miss;[left;left;exact Test|right;exact Range]. }
unfold w2w in Fetch;destruct Ex as[E|E];rewrite E in Fetch.
* exact(YcmD false a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
* exact(YcmD true a u(path_mapped _ _ _ _ M Site)Fetch Body Live).
+ intros[[[Cases _]_]_];exfalso;apply Placed.
destruct Cases as[[Cl|[Cases _]]_];[now left|].
destruct Cases as[Done|(pc & b & Pc & Fetch & Bad & _)];[now left|right;exists pc,b;auto].
- pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
destruct(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia))
as(hp & fp & sp & (H & _) & _ & Max & _).
destruct(Yj7A start(dec_clock x)y bs tx msg fence first hp j
(path_mapped _ _ _ _ M Visit)(Ycgd start x Bank)H Max Run W
(Yaxi x(dec_clock x)bs tx msg fence first eq_refl Keys))as[End|Fail].
+ exact End.
+ contradiction.
Qed.
End QbHn.

Module QbAc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qaib BBPc QbOz QdA QHo QI4 Qjf Qfq Qb8 QaK Qdi Qa1 Qbj Qap Qca QaE QbQ Qaj Qc6 Qahs QRg QbE Qa5 QQ QaQ QbS QiT Qcy Qab Qkv Qai QaH QcO Qzr QJ QbHn Qlc QaLq QTj Qaa QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Lemma YgCP input ctxt s0 k a u ev rec(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
w2n op=86 \/w2n op=87 \/w2n op=53 ->
mapped a ->YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
Yab a ev ->evaluate(Yz,a)=(None,u) ->
Ydo a u ev rec /\Yab u ev.
Proof.
intros D start Site Fetch Byte M Fr Gap Live Buf Run.
assert(Entry:YE4 a)by(exists ev,rec;exact(conj Fr(conj Gap(conj(proj1 Live)Buf)))).
assert(Both:Ydo a u ev rec /\YE4 u).
{ pose proof Fetch as F0;unfold w2w in Fetch.
destruct Byte as[Eq|[Eq|Eq]];rewrite Eq in Fetch.
- exact(conj(Yaj2 false a u ev rec Fetch M Fr Gap Live Run)
(Ycqq false a u M Fetch Run Entry)).
- exact(conj(Yaj2 true a u ev rec Fetch M Fr Gap Live Run)
(Ycqq true a u M Fetch Run Entry)).
- exact(conj(Yamj input ctxt s0 k a u ev rec D Site Fetch M Fr Gap Live Run)
(Ydia input ctxt s0 k a u op D Site F0 ltac:(rewrite Eq;right;now left)M Run Entry)). }
destruct Both as(B & p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YD in Act,A;rewrite Act in A;injection A as <-;exact(conj B Out).
Qed.

Definition YgCg {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
Yd9l(dec_clock x)y j ->
YbL start y /\Ym4 bs tx msg fence first y.

Theorem Yj8C input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
YgCg start head lower bs tx msg fence first Inv ->
YgCR start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Bad.
destruct(classic(Yd9l(dec_clock x)y j))as[Rest|Small].
{ exact(Other x y j Past On Run Next Lx Ly Cut W Bank Keys Rest). }
assert(NC:~YbM(dec_clock x)y j)by(intro H;apply Small;now left).
destruct Bad as[C|(pc & b & Pc & Fetch & Check)];[contradiction|].
assert(Byte:w2n b=86 \/w2n b=87 \/w2n b=53).
{ destruct(classic(w2n b=86 \/w2n b=87 \/w2n b=53))as[Yes|N];[exact Yes|exfalso];apply Small;right;exists pc,b;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(YgCP input ctxt s0 k _ u ev rec b D Site Fetch Byte Ma Fr Gap Live Buf Call).
- pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YajZ _ start(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & ->)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YgCP input ctxt s0 k a u ev rec b D Site Fetch Byte Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(Yaxi u(Yjq(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yb6g bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _
(Yaxi x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Yer a b).
{ left;right;right;right;destruct Byte as[J|[J|J]];[right;left;exists false|right;left;exists true|left];exact J. }
intros owns R;exists owns;split;[|auto].
exact(proj1(YbL6 a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(Ycz a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QbAc.

Module QaAr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaib QGu QuN QK7 Qkh QbOz QjJ QdA QI4 Qjf Qfq Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qai QaH Qor QJ Qac QbAc Qlc QaLq Qaa QN QG Qay QQQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Definition YakB(b:word 8):=YjQ b \/w2n b=64 \/w2n b=92.

Lemma Yj7x input ctxt s0 k lower head x y j pc(b:word 8)
bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
YakB b ->
(forall a u,Yl a=Yl x ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
YeG a u bs tx msg fence first) ->
YbL start y /\Ym4 bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar Pass.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Member:List.In(w2n b)YauJ).
{ destruct Ar as[[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]]|[->| ->]];unfold YauJ;cbn[List.In];tauto. }
assert(Watch:forall u ev rec,let a:=Ybj(Ya2(dec_clock x))pc in
reached QG.entry_call start Yz a ->mapped a ->YG ev ->
w2n rec+104<=w2n ev ->Yaw a ev rec ->evaluate(Yz,a)=(None,u) ->Ydo a u ev rec).
{ intros u ev rec a Caller M0 Fr Gap L Call.
destruct Member as[B|[B|Arith]].
- change(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(Yapw input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- change(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w(w2n b))))in Fetch;rewrite <-B in Fetch.
exact(Yamj input ctxt s0 k _ u ev rec D Caller Fetch M0 Fr Gap L Call).
- assert(C:YYo(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YRA input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M0 Fr Gap L Call). }
split.
- refine(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
pose proof(Watch u ev rec Site Ma Fr Gap Live Call)as B.
split;[exact B|].
destruct(Ydia input ctxt s0 k _ u b D Site Fetch
Member Ma Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 Live)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YD in Act,A;rewrite Act in A;injection A as <-;exact Out.
- pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl Live)as Entry.
pose proof(Ycz a ev rec Entry)as Small.
destruct(Watch u ev rec Site Mi Fr Gap Entry Call)
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(Yaxi u y bs tx msg fence first End _).
refine(Yb6g bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _
(Yaxi x a bs tx msg fence first eq_refl Keys)).
exact(Pass a u eq_refl Site Fetch Call).
Qed.

Import HostMemory.
Definition YgCf {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) /\
Ypr(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~YakB b) ->
YbL start y /\Ym4 bs tx msg fence first y.

Theorem Yj7y input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
(forall x a u(b:word 8),Live x ->YakB b ->Yl a=Yl x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
YeG a u bs tx msg fence first) ->
YgCf start head lower bs tx msg fence first Live ->
YgCg start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Pass Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbM(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data)];[contradiction|].
destruct(classic(YakB b))as[Ar|Not].
- exact(Yj7x input ctxt s0 k lower head x y j pc b bs tx msg fence first
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Ar(fun a u=>Pass x a u b Lx Ar)).
- apply Other;right;exists pc,b;tauto.
Qed.
End QaAr.

Module Qbxn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qadj BBCopy QbOz Qj2 Qb9 QdA Qaju Qau Qjf Qfq Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj Qc6 Qajw Qqd QbE Qa5 QQ Qajv QaQ QVa QSC QEB QbS Qcy Qajg Qab Qkv Qai QcL QaH Qor QJ QaAr Qlc QaLq Qaa QaR QN QG Qay QmK Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma YeQ3 input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
Yl4 a v ->eval a Yan=Some(ValWord(n2w v)) ->
evaluate(Yz,a)=(None,u) ->mapped a ->Y7 a ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
Ydo a u ev rec /\Yab u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(Ycz a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(YdCe input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(YQB start a M(Yad guestAst _ s0 D)Site)Body).
- destruct(Yub a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(Ybc0 input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(Ybc0 input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(Yc3G input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(YcXI input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YaIB a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YdGZ a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YD in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(YdJE input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(YaTS a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(Ycb5 true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+ exact(Ycb5 false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.

Lemma Yj8j input ctxt s0 k lower head x y j pc(b:word 8)
bs tx msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
Yl4(Ybj(Ya2(dec_clock x))pc)(w2n b) ->
w2n YF<=w2n bs ->YZ x bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->
YbL start y /\Ym4 bs tx msg fence first y.
Proof.
intros D start U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge R Prefix.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
- refine(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros u Site Call Ma Arena ev rec Live Buf Fr Gap.
exact(YeQ3 input ctxt s0 k _ u(w2n b)ev rec D M Site Test Fetch Call Ma Arena Live Buf Fr Gap).
- pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(q & u & byte & cost & Q & _ & Call & _ & End & _)];[contradiction|].
rewrite Pc in Q;injection Q as <-.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl Live)as Entry.
pose proof(Ycz a ev rec Entry)as Small.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y7 a)by exact(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(proj1(YeQ3 input ctxt s0 k a u(w2n b)ev rec D M Site Test Fetch Call Mi Arena Entry Buf Fr Gap))
as((Et & More) & Obs).
pose proof(proj1 Entry)as(E & Cur & _).
refine(Yaxi u y bs tx msg fence first End _).
refine(Yb6g bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest(proj1 Et)(proj1(proj2 Et))Obs _
(Yaxi x a bs tx msg fence first eq_refl Keys)).
pose proof(Ya1 x a bs tx msg fence first eq_refl owns R)as Ra.
pose proof Ra as(hp & old & fresh & warm & Hp & Al & Max & _).
destruct(Yadz input ctxt s0 k a u(w2n b)ev rec hp D Site Test
(YQB start a M(Yad guestAst _ s0 D)Site)Mi Arena Entry Buf Fetch Fr Small Gap Hp Max Call)
as(_ & Ks & Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(YaFq a u bs tx msg fence first extra owns(w2n bs)T Ra Prefix(N.le_refl _)_ _ _ Dom Be _).
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ apply Ks;cbn;tauto.
+ intros h H addr Low Bound;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-;apply Keep;lia.
Qed.

Import HostMemory.
Definition YgCh {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) /\
Ypr(w2n b)=false /\w2n b<>86 /\w2n b<>87 /\w2n b<>53 /\~YakB b /\
~Yl4(Ybj(Ya2(dec_clock x))pc)(w2n b)) ->
YbL start y /\Ym4 bs tx msg fence first y.

Theorem Yj8k input ctxt s0 k lower head bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop) (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
(forall x,Live x ->YZ x bs tx msg fence first owns) ->
YgCh start head lower bs tx msg fence first Live ->
YgCf start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Sponge Prefix Tables Other x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbM(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar)];[contradiction|].
destruct(classic(Yl4(Ybj(Ya2(dec_clock x))pc)(w2n b)))as[Test|Not].
- exact(Yj8j input ctxt s0 k lower head x y j pc b bs tx msg fence first owns
D U P At Past On Run Cut W Bank Keys NC Pc Fetch Test Sponge(Tables x Lx)Prefix).
- apply Other;right;exists pc,b;tauto.
Qed.
End Qbxn.

Module QZP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qo3 Qd6 BBPc QbOz Qj2 QLW QjJ QdA Qjf Qfq Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj Qc6 QbE Qa5 QQ QaQ QbS QiT Qcy Qer Qab Qkv Qai QaH Qx9 QcO Qzr QJ Qlc QaLq Qbxn Qaa QN QaiI Q8x Qkf QG Qay Qr9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma payment_rejected {F}(a u:state 64 F)ev rec(b:word 8):
YtJ a b \/Ytl a b ->
eval a Yan=Some(ValWord(w2w b)) ->
mapped a ->YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
Yab a ev ->evaluate(Yz,a)=(None,u) ->
Ydo a u ev rec /\Yab u ev.
Proof.
intros[Early|Short]Fetch M Fr Gap L Buf Call.
- exact(conj(YaqZ a u ev rec b Early Fetch M Fr Gap L Call)
(YfSo a u ev rec b Early Fetch M Fr Gap L Buf Call)).
- pose proof Short as(other & Active & Test).
pose proof(proj1(proj1 L))as Ev;unfold YD in Active,Ev;rewrite Ev in Active;injection Active as <-.
pose proof(YatK a u ev rec b M Fr Gap L Test Fetch Call)as B.
split;[exact B|].
destruct(Ye7Q a u b M Short Fetch Call
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YD in Act,A;rewrite Act in A;injection A as <-;exact Out.
Qed.

Lemma Ybik(b:word 8):
Ypr(w2n b)=false ->w2n b<>86 ->w2n b<>87 ->w2n b<>53 ->~Yabi b.
Proof.
intros Bad J Ji Data.
unfold Ypr,Y9n,YaJl in Bad.
repeat rewrite orb_false_iff in Bad.
repeat rewrite N.eqb_neq in Bad.
destruct Bad as((Ex & Sw) & NotSwap & Push & Effect).
intros[C|[P|[S|[D|[([] & Jump)|([] & X)]]]]].
- change(YvU YcE 3(w2w b)=false)in Effect;congruence.
- apply andb_false_iff in Push;destruct Push as[H|H];apply N.leb_gt in H;lia.
- apply andb_false_iff in NotSwap;destruct NotSwap as[H|H];apply N.leb_gt in H;lia.
- contradiction.
- exact(Ji Jump).
- exact(J Jump).
- exact(Sw X).
- exact(Ex X).
Qed.

Import HostMemory.
Definition YdLC {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) /\
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b /\YcxA a(w2n b) /\~Yl4 a(w2n b) /\
reached driver head Yz a /\
exists u,evaluate(Yz,a)=(None,u) /\y=Yjq(dec_clock x)u pc) ->
YbL start y /\Ym4 bs tx msg fence first y.
Theorem Yj8x input ctxt s0 k lower head bs tx msg fence first Inv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
YdLC start head lower bs tx msg fence first Inv ->
YgCh start head lower bs tx msg fence first Inv.
Proof.
intros D start U P At Other x y j Past On Run Next Lx Ly Cut W Bank Keys.

intros Cases;specialize(Other x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbM(dec_clock x)y j))as[C|NC];[apply Other;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & Bad & J & Ji & Data & Ar & Read)];[contradiction|].
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ycf head x Past)as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Inside))as Mi.
destruct(YajZ _ head(dec_clock x)y(proj1 Mi)Inside Run)as[Fin|(q & u & Q & Site & Call & End)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done & Fm & FinRun & ->).
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
destruct(classic(YtJ a b \/Ytl a b))as[Reject|OK].
2:{ assert(No:~Yer a b)by(intros[Price|R];[exact(Ybik b Bad J Ji Data Price)|contradiction]).
pose proof(Yabd a b(fun H=>Ar(or_introl H)) (fun H=>Ar(or_intror(or_introl H)))
(fun H=>Ar(or_intror(or_intror H)))No)as K.
apply Other;right;exists pc,b.
exact(conj Pc(conj Fetch(conj No(conj(YaCs a _ Read K)(conj Read(conj Site(ex_intro _ u(conj Call End)))))))). }
split.
- refine(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Run Cut Bank W NC Pc _).
intros v Here E Ma Arena ev rec Live Buf Fr Gap.
exact(payment_rejected a v ev rec b Reject Fetch Ma Fr Gap Live Buf E).
- subst y.
destruct Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl Live)as Entry.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site))as Ma.
destruct(payment_rejected a u ev rec b Reject Fetch Ma Fr Gap Entry Buf Call)
as((End & Obs) & _).
pose proof(proj1 End)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(Yaxi u(Yjq(dec_clock x)u pc)bs tx msg fence first eq_refl _).
refine(Yb6g bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest Et Ct Obs _
(Yaxi x a bs tx msg fence first eq_refl Keys)).
assert(Pr:Yer a b)by(now right).
intros owns R;exists owns;split;[|auto].
exact(proj1(YbL6 a u ev rec b bs tx msg fence first owns Pr Fetch Ma Fr
(Ycz a ev rec Entry)Gap(proj1 Entry)Call R)).
Qed.
End QZP.

Module Quk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qj2 Qho QjJ QdA QY QaK Qdi Qa1 Qbj Qca Qak QaE Qqr QbE Qa5 QaQ QiT QaH QcO QJ Qac Qag QnF Qlc QiS QZP QN Qay Qbh QmK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition payment_history {F}(Live:state 64 F->Prop)head x:=Live x /\live_history Live head x.

Lemma Yj76 {F}(Live:state 64 F->Prop)head x:
live_history Live head x ->live_history(payment_history Live head)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition YdLW {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j \/exists pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) /\
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b /\List.In(w2n b)Yfi /\~Yl4 a(w2n b) /\
reached driver head Yz a /\
exists u,evaluate(Yz,a)=(None,u) /\y=Yjq(dec_clock x)u pc) ->
YbL start y /\Ym4 bs tx msg fence first y.
End Quk.

Module QcK9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QvL Qiq Qbe Qayy QaQ8 QaTb QaYJ QaSw QT Qah QRi Qax Qa21 QxC Qan QaK QcI Qdg Qs1 Qij Qss QQ Qab Qai QcL Qf9 Qh7 Qaf QfO QJ QaW Qag QNg Qaa QN Qa3 QG Qaw Qae QaNq QaNW QBn.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=YZD(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(YaE leaf_site YlE)(functions guestAst)=true /\
forallb(YaE leaf_site Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qah.entry_ok YNf YaOj)(functions guestAst)=true /\
Qah.keeps_key YNf YaOj Yu9=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yivr input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yu9 s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals s) ->lower<=clock t ->
evaluate(Yu9,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y7 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkX leaf_site start s Yu9 lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(YfQP input ctxt s0 k sys Yu9 s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached Yu9 s p u ->FLOOKUP(globals u)YNf=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yam _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjF(Ykk 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YF<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ rewrite(YDW sys s _(YN _ _(proj1 M)_ _ Sys)Path),Base in G;injection G as <-;exact BsBound. }
refine(YfjC s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl
(YfjG start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZB input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(YwH _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkX YGl start u Yvd lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem YiwV input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals s) ->lower<=clock t ->
evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(YvS _ s s t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yu9,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys Yu9(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(Yf6 _(YbP 8)q ltac:(vm_compute;reflexivity)
y last _(YcV _ _ _ _ C L)Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(Yivr input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Theorem YfQT input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YIa x ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals x) ->lower<=clock t ->
evaluate(YIa,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
Ydbl x sp lower floor ->Yfkk x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YcbP x y YIa sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(Qh7.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaN _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(YcV _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(YiwV input ctxt s0 k sys _ z sp lower val base D M B Sys
(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QcK9.

Module QcLa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaIr QahW QaYJ QaS7 QT QRi Qfq QcYn QaK Qij QQ Qh7 Qaf QJ Qaa QN Qa3 QG QJW Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Lemma YfQ9 input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->reached QG.entry_call start main sys ->reached main sys YIa s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
forall site x,lreach YIa s site x ->
QJ.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
Yuy x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ L))as Site.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Site))as C.
destruct(YfQP input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
rewrite(YDW sys x _(YN _ _(proj1 M)_ _ Sys)Site),G in B;injection B as <-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yhki(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_ & Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.

Theorem Yiwy input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->
Yfkj h rec ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms & _)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(Qh7.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(YhrT(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(Yn _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(YfQ9 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(Yn _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _(Ycz s ev rec(proj1 Bank))A)).
Qed.
End QcLa.

Module QaNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaIr QT Qah QlJ Qb8 QaK Qap QbQ Qaj Qba QuH QGB Qj9 QaTW QdN QQ Qab Qc8 QJ Qac Qag Qaa QN QZO QG Qaz Qby.
Import Qsb QW4 QVO QEZ Qfq QY QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,
reached Yz s(Yh guestFn_op_sload)h ->Yl h=Yl s ->
forall bs pl rows n bo arr tx log builder msg fence first a b,
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev.

Theorem YcCD input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
storage_read_frames s ev rec ->qbb s ev rec t /\Yj t ev 112=Yj s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sload)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sload,h)=(r,z) ->Yaf r ->
qbb s ev rec z /\Yj z ev 112=Yj s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Yoe s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Yld8 h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack & Obs) & Bz) & Slot).
split;[|unfold Yj;rewrite <-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(YcBz s t ev rec 84 ltac:(cbn;tauto)Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(Y4A s ev rec Fr Gap St)as(_ & Hand & _).
refine(YTS Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(Ycz s ev rec St)Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(Y4A z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold Yj in Slot;now rewrite <-Slot.
Qed.
End QaNz.

Module QaJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaKE QaS8 QaSw QT QRi QcK9 QcLa Qau Qfq Qb8 QaK Qaj QaNz QQ Qai Qaf QJ QaW Qaa QN QG.
Import Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfQt lower(s:S)(ev rec:word 64):=forall h,
reached Yz s(Yh guestFn_op_sload)h ->Yl h=Yl s ->YbVd h lower.

Theorem YaqS input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->
lower<=clock t ->Yaw s ev rec ->YfQt lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs0 & Ts & _).
rewrite(YDW s h _(YN _ _(proj1 M)_ _ Sys)Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P(Cache h Body E))as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec Live)(YfQT input ctxt s0 k s x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec Live)Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yiwy input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
exact Frames.
Qed.
End QaJl.

Module QvU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaIr QT Qah QlJ Qb8 QaK Qap QbQ Qaj Qba QuH QGB Qj9 QaTW QdN QQ Qab Qc8 QJ Qac Qag Qaa QN QZO QG Qaz Qby.
Import Qb4v QaJl QRi QaRQ Qto Qai Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YZJ(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b /\
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first.

Theorem YaqT input ctxt s0 k(s t:S)ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,t) ->
lower<=clock t ->Yaw s ev rec ->YG ev ->
YZJ start s ev rec ->YfQt lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & L & Head)h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yoe s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k s _ _ D Site At)as(block & B & Sk).
rewrite(YDW s h _(proj1 Ms)At),Bs in B;injection B as <-.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(TimeS:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(YivD input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(Ye8O start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(YbHv start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia)Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End QvU.

Module Qc6g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaIr QaA7 Qbh4 QaDt Qbgc QahW Qaqw QT Qa2 QaaD Qfq FirstDirectRows Qt5 Qap QFC QaiY Qij QaV Qnf Qj9 QdN QQ Qa6 QeV QhJ Qd7 QJ QN Qa3 Qaz Qby Qae.
Import Qab Qsb QZ QY Qbe Qd6 QaVh Qd1 Qis Qa1V Qk5 QVO Qag QbQ Qbr Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Import Qao Qjf QaTW QaPr QbuA QUk.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YeXO {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
Ydo h x ev rec ->
Yfki(set_locals ls(dec_clock x))msg.

Theorem Ylen {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
YeXO h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
qbb h ev rec t /\Yj t msg 32=Yj h msg 32.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames World Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Low:w2n(msg+n2w 32)%w+8<=scratchStart)by lia.
set(Q:=fun y:state 64 F=>qbb h ev rec y /\Yj y msg 32=Yj h msg 32).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y _ Eq _ _(B & Ptr);split;[exact(YoF h x y ev rec Eq B)|unfold Yj;rewrite(f_equal(@fst _ _)Eq:memory y=memory x);exact Ptr]).
refine(YZa(Yh guestFn_op_sload)h Q Move YcWx _ M Ygj8 r t(conj Live eq_refl)Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YcWx in Ch;apply orb_true_iff in Ch as[Other|Ch].
{ apply orb_true_iff in Other as[Stack|Read].
- apply YsG;intros x b ls rt o z At(W & Ptr)En Body Flow.
split;[exact(YTY _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At W En Body Flow)|].
destruct(YSY x ev rec _ Fr Gap(proj1(proj1 W))Low)as(Clear & _ & Sx).
exact(eq_trans(proj2(proj2(YBk _ h ev rec _ _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Sx En Body Flow)))Ptr).
- intros x b ls rt o z At W(vs & VsArgs & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 5 f Read vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W). }
unfold YawD in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W & Keep)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
destruct(Ywn guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
split;[|rewrite <-Keep;apply Words;right;lia].
refine(YBb h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W & Keep)En Body Flow.
pose proof(Ycz x ev rec(proj1(proj1 W)))as Floor.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
split;[|rewrite <-Keep;apply Words;right;destruct Order;lia].
refine(YBb h x z ev rec Fr Gap _ _(proj1 W)(proj2 W));[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+ destruct(YbQh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
split.
2:{ exact(eq_trans(YhcX(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first ev v
Mx Fr E K Links Order R' Body)Keep). }
refine(YBb h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- intros addr A;exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body addr(N.le_trans _ _ _ Floor A)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(World site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as Wsite.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YbQ2(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
split.
2:{ exact(eq_trans(Yhcs(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first v
Mx R' K Order Wsite Body)Keep). }
refine(YBb h x z ev rec Fr Gap _ _(proj1 W)(proj2 W)).
-- exact(YbM9(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YbzI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))
(YbwU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))H)Body).
Qed.
End Qc6g.

Module QdFr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QiD QY QT Qah QlJ Qfq Qb8 Qan QaK Qap QaE QbQ Qaj Qba QuH QGB Qj9 Qsb QaNz QdN QQ Qab Qc8 QJ Qac Qag QUk Qc6g QW4 Qaa QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yld1 input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n bs ->
storage_read_frames s ev rec ->(forall h,reached Yz s(Yh guestFn_op_sload)h ->Yl h=Yl s ->
YeXO h rec bs pl rows n bo arr tx log builder msg fence first ev) ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap(e & rr & a & b & _ & _ & _ & (E0 & _) & L)Sponge Frames World.
pose proof St as((A0 & _) & _).
unfold YD in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YaJP s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YSY s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(YTS Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(Ycz s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(Yoe s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u A;pose proof(Yn _ _ _ _ _ _ At A)as R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key. }
pose proof(Ylen h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live))))Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia)Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh) (World h At E)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live))Body Flow)as(((Stack & Obs) & Bz) & Slot).
refine(YVx z ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory s)in Slot.
exact Slot.
Qed.
End QdFr.

Module QaLZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYI QjB QaAD QaA7 QbwA QahW QT QlJ QRi QvU Qb8 QaK Qap Qaj QuH QGB Qij QdN QQ Qab Qai QXN Qao QJ Qac Qag Qc6g QaBp Qaa QaG QN Qar Qa3 QG Qad QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition Yc4x {F}(s:state 64 F)msg:=
forall hp ws item,YbR s hp ws item ->
w2n ws<=w2n msg /\Yat(Yb8f msg)item.

Theorem YiwD input ctxt s0 k lower sys ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yaw sys ev rec ->YG ev ->YZJ start sys ev rec ->
Yc4x(Yl sys)msg ->
forall h,reached Yz sys(Yh guestFn_op_sload)h ->Yl h=Yl sys ->
forall bs pl rows n bo arr tx log builder fence first,
Yak h bs pl rows n bo arr tx log builder msg fence first ->
YeXO h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start Site U P Cut St Fr(bs & pl & rows & n & bo & arr & tx & log & builder & other & fence & first & a & b & L & Head)
Gap h At E b1 p1 r1 n1 o1 a1 t1 l1 g1 f1 i1 R1 site x args bd ls rt z v Lex Call En Run _ _.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yoe sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(YDW sys h _(proj1 Ms)At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(YcV _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Yfg(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
refine(Yixb input ctxt s0 k lower sys _ msg D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
destruct R1 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & Size0 & First0 & _).
destruct(Ycba h y h0(proj1 Mh)Ptr Bound ToY)as(top & Htop & Grow & Max).
destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & Sep).
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(Yamh(Yl h)h ws item kb bs pl rows n bo arr tx log builder other fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YXX h bs pl rows n bo arr tx log builder other fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QaAD.Yca7 h bs pl rows n bo arr tx log builder other fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((_ & _ & (_ & Skx) & _) & Out).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YbDu x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder other fence first
(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Ybow(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder other fence first
Yck[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj Low(conj _ Sep))))));lia.
Qed.

Import QY QaE Qan QaJl QdFr QbQ QiD.
Theorem YldU input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->YZJ start s ev rec ->Yc4x(Yl s)msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run St Buf Fr Gap Warm Sponge U P Time Head Apart.
pose proof(YaqT input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
refine(Yld1 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first
D Site Fetch Run St Buf Fr Gap Warm Sponge
(YaqS input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)_).
intros h At E.
refine(YiwD input ctxt s0 k lower s ev rec msg D Site U P _ St Fr Head Apart
h At E bs pl rows n bo arr tx log builder fence first _).
- rewrite Run;exact Time.
- destruct Warm as(e & r & aa & ak & _ & _ & _ & _ & L).
exact(proj1(Yoe s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)).
Qed.
End QaLZ.

Module QdFs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QayB QK8 QaAD QaA7 Qaqw QT QsA FirstDirectRows Qt5 Qap Qij QaV Qnf Qj9 QaTW QdN QQ Qa6 Qbc QeV Qab Qd7 Qao QJ QaW8 QaG QN Qa3 Qaz Qby.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yj1s {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:
let Pass:=fun s t=>Ykz s t bs tx msg fence first sel in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YawD f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first)
by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(Yaxd x z _ _ _ _ _ _(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold YawD in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywn guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G & W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:Yeu f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G & _ & _ & _ & W & _).
exact(Buf G(or_intror W)).
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
refine(YhT x c z bs tx msg fence first _(YnN x c _ _ _ _ _ _ eq_refl)_).
pose proof(Ygza c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yh5 x c fl ev a' b' eq_refl Car)L
Order(Yhy x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post & Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+ exact(Get eq_refl v eq_refl).
Qed.
End QdFs.

Module QcbY.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QNy QaKb Ql7 QT Qtr QxC QeP QjK Qao Qac QN Qa3.
Import QaUx Qe7 QBl QJ QQ Qag Qap Qcf QaV Qbr Qae Qni.
Import Parameters.
Import Qaa Qd6.
Import Qab.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.


Lemma YeGh {F}(h t x z:state 64 F)ev rec site args body ls rt r v:
mapped h ->YG ev ->Ya0 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall p,w2n p+8<=scratchStart ->memory t p=memory z p.
Proof.
intros M Fr St Run Good At Here En Body.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YP _ _ _ _ Body Mx)as Mz.
destruct(YBI YcCw(strlit "get_storage") (Yh guestFn_op_sload)
YayN h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold YayN in Rest.
apply Yhi in Rest;destruct Rest as[[-> ->]|(p & l & ty & w & u & _ & _ & _ & _ & Later)].
2:{ exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YayN,mid))as[out last]eqn:Exit.
destruct(YrI _ _ _ _ _ Prefix out last Exit)as(end_ & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
cbn[YJ]in Here;destruct Here as(_ & Ha);subst args.
destruct En as(vs & Args & Look & Left).
unfold YayN in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_ && _)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in *;set(entry:=s)in * end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as <- <-.
destruct(Ysx tail entry y ev rec 5 result
ltac:(vm_compute;reflexivity)Mz Fr St Post ltac:(destruct result;[exact Good|contradiction]))as(_ & _ & Words).
intros p Hi;rewrite(f_equal fst Same:memory t=memory y);exact(Words p Hi).
- injection Exit as <- <-;destruct Good.
Qed.
End QcbY.

Module Qbiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QK8 QaIr QT Qap QaV Qj9 Qsb QaTW QdN QQ Qa6 Qv3 Qao QJ QdFs QmP QN Qa3 QBl Qaz Qby Qad.
Import QcbY QaiY QeV Qd7 QjA Qaq Qag QaR Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition Ybt9 {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=
forall X,YZ x bs tx msg fence first X ->
forall b len addr,X b len ->sel b len ->w2n msg+176<=w2n b ->YA b len addr ->
memory z addr=memory x addr.

Theorem YgyN {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:
let Pass:=fun s t=>Ykz s t bs tx msg fence first sel in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->Pass h x ->Ybt9 x z bs tx msg fence first sel) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->
Ybt9 h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=Ybt9 h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:I t).
2:{ destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(proj2(Yca8 I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(YnN h h _ _ _ _ _ _ eq_refl))Q Run Good)).
- intros x z E D B[Prior|Result];[left|now right].
refine(YhT h x z _ _ _ _ _ _ Prior(Yaxd x z _ _ _ _ _ _ _ _)).
+ intros owns R;refine(Yiz x z _ _ _ _ _ owns R D B _ _).
* intros k _;now rewrite(f_equal snd E:globals z=globals x).
* intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+ intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank & Prior)En Body Flow.
split;[exact(YTY _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(YhT h x z _ _ _ _ _ _ Prior(Yaxd x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(YsX x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site & f & args & body & ls & rt & r & Writer & At & Here & En & Body & Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
pose proof(YBb h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(YeGh h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx & Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YA in Cell;lia. }
left;refine(YhT h x z _ _ _ _ _ _ Prior
(Yj1s sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qbiv.

Module QbY1.
Import QTS.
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
Import QY QT QU QeO Qb8 QaK QZ Qap QaV QhE QQ Qbp QaH QJ Qac Qag QiU QN QEZ Qay QhH.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Theorem YdTM {F}(s t:state 64 F)ev rec l op name body:
(exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP Yi name=Some([], (body,One)) ->eval s Yan=Some(ValWord(n2w op)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached Yz s(body)h ->
Yl h=Yl s ->evaluate(body,h)=(o,y) ->
Yaf o ->placeP y ev rec l) ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Route Fn Fetch M Fr Gap WW Call.
pose proof(Yis _ s s t(n2w op)(proj1 M)(reached_root Yz s)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w op))=(r,z) ->Yaf r ->
placeP z ev rec l).
{ intros z r Run Fl.
assert(Done:forall h t' o,reached Yz s(body)h ->
Yl h=Yl s ->evaluate(body,h)=(o,t') ->
Yl z=Yl t' ->QaV.Yaf o ->placeP z ev rec l).
{ intros h t' o At En Exec End Flow.
exact(placeP_data t' z ev rec l(f_equal(@Yx _)End) (WW h t' o At En Exec Flow)). }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YyM _ s(YaY s(n2w op))z op _ _ rv Route Fn(proj1 M)Hop DL Run)
as(h & t' & value & At & En & Exec & End).
exact(Done h t' _ At En Exec End I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YyL _ s(YaY s(n2w op))z op _ _ exn Route Fn(proj1 M)Hop DL Run)
as(h & t' & At & En & Exec & End).
exact(Done h t' _ At En Exec End eq_refl).
}
set(en:=YaY s(n2w op)).
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w op)kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem YdXr {F}(s t:state 64 F)ev rec l op:
List.In op Yz4 ->eval s Yan=Some(ValWord(n2w op)) ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
(forall h y o,reached Yz s(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(o,y) ->
Yaf o ->placeP y ev rec l) ->
evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Byte.
exact(YdTM s t ev rec l op(Ye78 op) (Yh(Ytm op))
(YEX op Byte)(YEW op Byte)).
Qed.
End QbY1.

Module QcLb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qkh QK8 Qart QbjZ Qbrr QcvD QT Qah QlJ QvU QaJl Qgw Qfq QeJ QaK Qap QbQ Qaj Qba QuH QGB QaV QhE Qj9 Qsb QaNz QaTW QdN QQ QbZ QbS QqM Qab Qai Qc8 Qao QJ Qac Qag Qbiv QUk QbY1 QW4 QeX QjA Qaa QN Qaq Qa3 QG Qk5 Qaz Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Definition YeGl(s:S)lower bs tx msg fence first ev rec tail:=
let sel:=fun b len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yef s p b len in
let Pass:=fun x y=>Ykz x y bs tx msg fence first sel in
forall g,reached Yz s(Yh guestFn_op_sload)g ->Yl g=Yl s ->
forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)g site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lower<=clock z ->qbb g ev rec x ->Pass g x ->Ybt9 x z bs tx msg fence first sel.

Theorem Yj1M input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->YZJ start s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab s ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->YeG s t bs tx msg fence first ->
YeGl s lower bs tx msg fence first ev rec tail ->
xinv ev rec tail l t /\YdV s t ev rec /\
(forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Head Nest Buf C Move Get.
pose proof X as(St & _ & Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & Hp & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YaqT input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YaqS input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
destruct(YcCD input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Site Fetch Run St Buf Fr Gap L Frames)as(((_ & Obs) & _) & _).
set(sel:=fun base len=>exists p r,List.In(p,r)((ev,rec)::tail) /\Yef s p base len).
set(I:=fun x:S=>placeP x ev rec l /\
forall p,Yls ev rec p ->w2n rec<=w2n p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p)).
assert(Handler:forall g y r,reached Yz s(Yh guestFn_op_sload)g ->
Yl g=Yl s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yaf r ->Ybt9 g y bs tx msg fence first sel /\I y).
{ intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yoe s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgC s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg & _) & Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
split.
{ refine(YgyN sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
refine(proj2(Yc9X I g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order
(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ _ _ _ Q Act Flow)).
- intros x z Eq(B & W);split;[exact(placeP_data x z ev rec l Eq B)|].
intros p Cl Hi Cell;exact(cellP_data x z ev rec p _ Eq(W p Cl Hi Cell)).
- intros site f args Stack Here x body ls rt o z At(Banks & B & W)En Body Good.
split;[exact(YTY _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Banks En Body Good)|].
split;[exact(Y1I _ g ev rec l Mg Fr Gap site f args Stack Here x body ls rt o z At B En Body Good)|].
intros p Cl Hi Cell;exact(YBk _ g ev rec p _ Mg Fr Gap Cl site f args Stack Here
x body ls rt o z At(W p Cl Hi Cell)En Body Good).
- intros x z Banks(B & W)Keys Words.
split;[exact(proj1(YdXV x z ev rec l Fr Gap(conj B(proj2 Banks))Keys Words))|].
intros p Cl Hi Cell;exact(YaoA x z ev rec p _ Fr Gap Hi(W p Cl Hi Cell)Keys Words).
- split;[exact(placeP_data s g ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ Cell;exact(cellP_data s g ev rec p _(f_equal(@Yx _)E)Cell). }
pose proof(YdXr s t ev rec l 84 ltac:(cbn;tauto)Fetch Ms Fr Gap
(fun g y r Hit E Act Flow=>proj1(proj2(Handler g y r Hit E Act Flow)))Run)as Post.
pose proof(Ycz s ev rec St)as Low.
assert(Keep:forall p,YdW s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YDs s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear & Hand & _ & Above & Live).
refine(YTS Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).

intros g y r Hit E Act Flow;exact(proj2(proj2(Handler g y r Hit E Act Flow))addr Clear Above Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yef s p base len ->
forall addr,YA base len addr ->memory t addr=memory s addr).
{ intros p rr Member base len Seg addr Cell.
destruct C as(owns & Rt & All).
destruct(All p rr Member base len Seg)as(Own & Floor).
assert(Below:w2n addr+8<=scratchStart).
{ destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YA in Cell;lia. }
destruct(YSY s ev rec addr Fr Gap St Below)as(_ & Hand & _).
refine(YTS Yz s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap Low Hand _ Run).
intros g y r Hit E Act Flow.
destruct(Handler g y r Hit E Act Flow)as(Pass & (Sy & _) & _).
refine(YVx y ev rec addr _ Below Sy _).
destruct(YnN s g bs tx msg fence first sel E owns Rt)as(Rg & Frame).
rewrite(Pass owns Rg base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell).
exact(Frame base len addr Own(ex_intro _ p(ex_intro _ rr(conj Member Seg)))Floor Cell). }
pose proof(Yb7e s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New & _).
exact(conj New(conj Obs Keep)).
Qed.
End QcLb.

Module QaKM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYI QjB Qb9 QaAD Qto QaA7 QbwA QahW QT QlJ QRi Qb8 FirstDirectRows QaK Qap Qaj QuH QGB Qij QdN QQ Qab Qai QXN Qao QJ Qac Qag QaLZ Qbiv QcLb QbuA QaBp QeX QjA Qaa QN Qar Qa3 QG Qad QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.

Import list.
Import ListNotations.
Local Opaque evaluate.

Definition YdEy {F}(s:state 64 F)(frames:list(word 64*word 64)) :=
forall hp ws item,YbR(Yl s)hp ws item ->
Yat(fun base len=>exists p r,List.In(p,r)frames /\Yef s p base len)item.

Theorem Yiwv input ctxt s0 k lower sys ev rec tail bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yaw sys ev rec ->YG ev ->
YcZ sys bs pl rows n bo arr tx log builder msg fence first ev a b ->
YMI start(Yl sys)bs pl rows n bo arr tx log builder msg fence first ->
Yc4x(Yl sys)msg ->
Ycn sys bs tx msg fence first((ev,rec)::tail) ->YdEy sys((ev,rec)::tail) ->
YeGl sys lower bs tx msg fence first ev rec tail.
Proof.
intros D start Site U P Cut St Fr L Head Gap(owns & R0 & All)Disjoint. unfold YeGl. intros h At E
x z site args bd ls rt v Lex Call En Run _ _ _. unfold Ybt9. intros X RX base len watch Own Pick High Cell.
pose proof Pick as(p & r & Member & Seg).
destruct(All p r Member base len Seg)as(Old & _).
pose proof R0 as(h0 & _ & _ & _ & Ptr & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Old)as(_ & SizeB & TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k sys D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yoe sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block & B & Sk).
rewrite(YDW sys h _(proj1 Ms)At),Bs in B;injection B as <-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).

pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(YcV _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Yfg(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }

destruct(Head kb Key)as(ws & item & Work & _ & Prefix).
destruct(proj1 Prefix)as(oldhp & _ & _ & _ & _ & Ready0).
destruct(Gap oldhp ws item Ready0)as(Low & _).
pose proof(Disjoint oldhp ws item Ready0)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
rewrite <-E in Prefix.
pose proof(Yamh(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QaAD.Yca7 h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))
Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx & Rx & (_ & Skx) & _) & Out).

pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
refine(Yfbe(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(lia)_ _ Run).
- exists X,base,len;exact(conj(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)
(conj Own(conj High Cell))).
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(Ycba h y h0(proj1 Mh)Ph Bound ToY)as(top & Htop & Grow & Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YbDu x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first
(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Ybow(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Yck[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))
as(last & Heap & _ & Limit & _ & Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as <-.

split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep base len c l Pick Hit).
Qed.

Import Qbj QaE QbE Qa5 Qcc QgK.
Definition YcWy {F}(start head:state 64 F)lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 F->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a u,Yl a=Yl x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,YaK x ev rec tail ->Ycn a bs tx msg fence first((ev,rec)::tail) ->
Ykh a bs pl rows n bo arr tx log builder msg fence first /\YdEy a((ev,rec)::tail).
End QaKM.

Module QaGz.
Import Qsk Qn5 Qck4 QaR Qar Qaq.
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
Import Qi7 Qavl QhC Qan5 QaGe QY Qan Qp7 Qap Qnl QaD QQ QbZ QJ QeR Qac QaUI QaG QN Qa3 Qae QT QU Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition Yg5n {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb watch:=
exists X base len prior address lo items,
YZ s bs tx msg fence first X /\X base len /\w2n msg+176<=w2n base /\YA base len watch /\
(forall q,List.In q items ->Yat X q) /\
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition Yc9g {F} lower(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target kb:=
Yak s bs pl rows n bo arr tx log builder msg fence first /\
YbS s bs tx /\
(exists prior address lo items,Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) /\
forall account after v,reached(Yh guestFn_set_storage)s(Yh guestFn_get_account_optional)account ->
Yl account=Yl s ->Ya account(strlit "addr")target ->
evaluate(Yh guestFn_get_account_optional,account)=(Some(panSem.Return v),after) ->lower<=clock after ->
forall prior address lo items,Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Ybs after bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.


Theorem Ykzo {F}(h x:state 64 F)ev cm target kb site args p ls rt v z lower
bs pl rows n bo arr tx log builder msg fence first:
let s:=set_locals ls(dec_clock x)in
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(YcL bs target \/Yb4 s bs tx msg fence first target) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yc9g lower s bs pl rows n bo arr tx log builder msg fence first target kb ->
Yc4w s msg /\
(forall watch,Yg5n s bs pl rows n bo arr tx log builder msg fence first kb watch ->
Ycyd s msg watch).
Proof.
intros s Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Query Run Time(Tables & Ix & Initial & Post).
destruct(YTt h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body & Addr & Key);subst p.
assert(ModeKey:(Yb4 s bs tx msg fence first target /\YbS s bs tx) \/
(account_key_phase true s tx target /\YeJ s bs target /\
(w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qhk.YdQ s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfL s bs tx target Ix Mode)as(T & Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb.
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
destruct Initial as(prior & address & lo & items & Rows).
exists prior,address,lo,items.
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time
(Ya4 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
- intros watch(X & base & len & prior & address & lo & items & RT & Own & High & CellW & Away & Rows).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,target,kb,X,base,len.
refine(conj RT(conj Own(conj High(conj CellW _)))).
refine(conj Tables(conj Low(conj B(conj L(conj Addr(conj Key(conj ModeKey _))))))).
intros account after rv Reach Same Arg Read.
exists prior,address,lo,items;refine(conj Away _).
exact(Post account after rv Reach Same Arg Read(N.le_trans _ _ _ Time
(Ya4 _ _ _ _ _ _ _ _ Reach Run Read))prior address lo items Rows).
Qed.
End QaGz.

Module QaR4.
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
Import Qi7 Qavl QhC Qbdq Qb9 Qao2 QCE Qiw QT Qan Qp7 Qnl QaD Qhk Qai Qao QJ QeR QaGz Qaa Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem Yk9i input ctxt s0 k lower s bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_storage)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(YcL bs target \/Yb4 s bs tx msg fence first target) ->
YbS s bs tx ->
(exists prior address lo items,Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items) ->
Yc9g lower s bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Query Ix Initial.
pose proof Initial as(p0 & a0 & l0 & i0 & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
refine(conj Tables(conj Ix(conj Initial _))).
clear Rows.
intros account after v At Entry Arg Run Time prior address lo items Rows.
pose proof(YcK s account bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L Entry Rows)as Ra.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Hit.
pose proof(YdD s account bs tx Entry Ix)as Ia.
destruct Query as[Sep|Created].
- assert(Mode:Qhk.YdQ account bs tx target).
{ destruct Sep as[Early|High];[|now left].
pose proof Ra as(_ & (_ & _ & _ & _ & _ & Ta & _) & _).
exact(transfer_low_key account bs pl rows n bo arr tx log builder msg fence first target Ta Ia Early). }
destruct(YfL account bs tx target Ia Mode)as(T & Bl).
exact(YaIP input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
- pose proof(Yb2 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YkJ account bs tx msg fence first target Ca Ia)as(T & Bl).
exact(Yax1 input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
D Hit U P Run Time Low B L target T Bl Arg Ra).
Qed.

Definition Yg5f {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb :=
YbS x bs tx /\
exists prior address lo items,Ybs x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Theorem Ye6G input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
body=Yh guestFn_set_storage ->
(YcL bs target \/Yb4 x bs tx msg fence first target) ->
Yg5f x bs pl rows n bo arr tx log builder msg fence first kb ->
let en:=set_locals ls(dec_clock x)in
(YcL bs target \/Yb4 en bs tx msg fence first target) /\
Yc9g lower en bs pl rows n bo arr tx log builder msg fence first target kb.
Proof.
intros D start Site U P Low B L Lex Here En -> Q(Ix & prior & address & lo & items & Rows)en.
assert(Query:YcL bs target \/Yb4 en bs tx msg fence first target).
{ destruct Q as[A|A];[now left|right].
exact(Yb2 x en bs tx msg fence first target(Ya1 x en bs tx msg fence first eq_refl)A). }
split;[exact Query|].
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
refine(Yk9i input ctxt s0 k lower en bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site Visit)U P Low B L Query(YdD x en bs tx eq_refl Ix)_).
exists prior,address,lo,items.
exact(YcK x en bs pl rows n bo arr tx prior log kb address builder msg fence first lo items B L eq_refl Rows).
Qed.
End QaR4.

Module QaBJ.
Import Qar.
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
Import Qi7 Qavl QhC Qbdq Qb9 Qao2 QCE Qiw QT Qan Qp7 Qnl QaD Qhk Qai Qao QJ QeR QaGz Qaa Qa3 QG.
Import Qas QbC8 QayB Qa9B QPb QaGd Qa6 Qbc QaR4 Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Definition row_guard:=word 64 ->list table_instance ->Prop.
Definition Ydx0 {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(Gd:row_guard) :=
YbS x bs tx /\
exists prior address lo items,Gd address items /\
Ybs x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.

Definition Yc9f(F:Type):= ((state 64 F * word 64) * row_guard)%type.
Definition YdWK {F}(x:state 64 F)bs tx msg fence first(origin:Yc9f F):=
Yb1(fst(fst origin))x bs tx msg fence first /\
(YcL bs(snd(fst origin)) \/Yb4 x bs tx msg fence first(snd(fst origin))).

Lemma YatI {F}(x y:state 64 F)bs tx msg fence first origin:
Yb1 x y bs tx msg fence first ->
YdWK x bs tx msg fence first origin ->YdWK y bs tx msg fence first origin.
Proof.
intros Pass(Before & Key).
split;[exact(YeA _ _ _ _ _ _ _ _ Before Pass)|].
destruct Key as[Old|New];[now left|right].
exact(Yb2 x y bs tx msg fence first _ Pass New).
Qed.

Section Step.
Context {F:Type}(bs pl rows:word 64)(n:word 64)(bo arr tx log:word 64)
(builder:Qas.builder_region)(msg fence first kb:word 64)(origin:Yc9f F).
Local Abbreviation Input:=(fun x:state 64 F=>Ydx0 x bs pl rows n bo arr tx log builder msg fence first kb(snd origin)).
Local Abbreviation Mode:=(fun x:state 64 F=>YdWK x bs tx msg fence first origin).

Lemma YaRH(x y:state 64 F):
88<=w2n kb ->w2n kb+128<=w2n bs ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52) ->
Input x ->Mode x ->Input y /\Mode y.
Proof.
intros Low Fit Order Gap After G D B W(Ix & prior & address & lo & items & OK & Rows)Query.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split;[exact(YaLd x y bs pl rows n bo arr tx log builder msg fence first kb
Tables Ix ltac:(lia)Order G D B W)|].
exists prior,address,lo,items;split;[exact OK|].
destruct Order as(Before & _).
destruct W as[Heap|[Early|Key]].
+ exact(Yx7 x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(lia)After(conj G(conj D(conj B Heap)))Rows).
+ exact(Yaae x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)ltac:(lia)After G D B Early Rows).
+ exact(YDo x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before Gap After G D B Key Rows).
- refine(YatI x y bs tx msg fence first origin
(YJG x y kb bs pl rows n bo arr tx log builder msg fence first Tables Low Fit Order G D B _)Query).
intros a End Away Clear;destruct W as[Heap|[Early|Key]];[exact(Heap a End)|exact(Early a Away)|exact(Key a Clear)].
Qed.
End Step.
End QaBJ.

Module QcbZ.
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
Import QcH Qh0 QgK QaG QaOF QcX QaIn Qar Qaq Qa6 Qbx Qa4.
Open Scope N_scope.

 
Lemma YeXu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
YbR s bs ws item ->sourceBase<=w2n ws ->Yb7 s ws bs ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ykh s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Low Placed(hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds).
pose proof(Ykw s bs ws item Low C)as Fit.
exists ws,item;split.
{ intros c len Seg;destruct(Fit c len(or_intror Seg))as(_ & _ & End);unfold YS;lia. }
split;[exact Placed|];split.
{ exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yh4 s s bs hp ws item C ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _(proj2 Group))(conj ND _))))))))))))))).
- intros r I;destruct(proj1 Group r I)as(R & Sep);split;[exact R|].
intros b len c k[Old|Cache]Seg;[exact(Sep b len c k Old Seg)|].
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r c k Group I Seg).
specialize(Fit b len Cache);left;lia.
- intros b len[Old|Cache];[exact(Bounds b len Old)|].
specialize(Fit b len Cache);lia.
Qed.




 
Lemma Ykyh {F}(s:state 64 F)hp bs tx msg tx' msg' item:
YsB bs tx msg item ->Yay s hp item ->
w2n hp<=w2n tx' ->w2n tx'+72<=w2n msg' ->YsB bs tx' msg' item.
Proof.
intros Old Ready Floor Gap b len Seg.
split;[exact(proj1(Old b len Seg))|].
pose proof(Yc1 s hp item b len Ready Seg);unfold YS;lia.
Qed.
End QcbZ.

Module QauL.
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
Import QbKm Q1H QGm Q8w QY QoU Qcc QaE QxN QcO QTj.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import ListNotations.

 
Definition YdQe {F}(x:state 64 F)ev(msg:word 64):=
forall b len,YcJ x ev b len ->w2n msg+176<=w2n b.




Lemma YdKy {F}(x s:state 64 F)ev msg Q:
memory s=memory x ->YdQe x ev msg ->Yiy s ev Q ->
forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data.
Proof.
intros E Floor(l & data & count & cap & Slot & (Ptr & _ & Size) & _ & _ & _ & _ & Bound & _)l' d S D Low.
rewrite Slot in S;injection S as <-;rewrite Ptr in D;injection D as <-.
apply(Floor data(8*cap));right;exists l,cap.
unfold Yj in Slot,Ptr,Size;rewrite E in Slot,Ptr,Size.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
exact(conj Slot(conj Ptr(conj Size(conj Small(conj Low eq_refl))))).
Qed.
End QauL.

Module QGU.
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
Import SourceSemantics.
Import Parameters.

Import Q8w QciE QaPf QY QT Qah Qce Qj7 QZ QbF Qap Qf7 QaE Qaj Qij QbK QQ QaQ QqM Qab Qai Q61 QkG QdW Qaf Qeo QoE QJ Qac Qag QiU Qcl Qn1 QN QG QkD Qam Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Import QauL Qcc Qcy QcY QeX Qbh QjA QoU QY.

Definition YrE {F}(x:state 64 F)msg:=
forall ev rec tail,YaK x ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->YdQe x p msg.

Lemma YbNq {F}(head:state 64 F)msg:
YmQ(YcY head) ->YHx head ->
YrE(YcY head)msg.
Proof.
intros(e & top & E & R & Tag)Fields ev rec tail(A & C & Ch)p r I.
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(Ylb _ e top _ Ch _(spill_root(YcY head)e top Tag))as Eq.
injection Eq as ->;destruct I as[Pair|[]];injection Pair as <- <-.
destruct(Fields e top E R)as(l & _ & _ & Slot & Scr & _ & Above).
intros b len Hit;change(YcJ head e b len)in Hit.
destruct Hit as[D|(v & cap & Name & Data & _ & _ & Low & _)].
- exfalso;exact(YcAJ head e b len Scr D).
- rewrite Slot in Name;injection Name as <-;pose proof(Above b Data);lia.
Qed.
End QGU.

Module QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qma Qa05 Quj Qax2 Q8w QY Qgw Qia QeJ QoU QZ Qap Qf7 Qcc QaE QbS Qcy QqM Qkv Qcf Qac QcY QN Qbh Qjp QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition Yal3 {F}(s:state 64 F)ev:=
forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
Yj s l 16<>panSem.Word(n2w 1).

 
Fixpoint packet_order {F}(s:state 64 F)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => Yal3 s ev /\packet_order s tail /\
forall b len,YcJ s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b
end.

Definition YtQ {F}(s:state 64 F):=
forall ev rec tail,YaK s ev rec tail ->packet_order s((ev,rec)::tail).

Lemma YgOF {F}(head:state 64 F):
YmQ(YcY head) ->YHx head ->YtQ(YcY head).
Proof.
intros(e & top & E & R & Tag)Fields ev rec tail(A & C & Ch).
rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(Ylb _ e top _ Ch _(spill_root(YcY head)e top Tag))as Eq.
injection Eq as ->.
destruct(Fields e top E R)as(l & _ & _ & Slot & _ & Cap & _).
split;[|split;[exact Logic.I|intros b len Item p r[]]].
intros q d Name _;change(Yj head e 88=panSem.Word q)in Name;rewrite Slot in Name;injection Name as <-.
change(Yj head l 16<>panSem.Word(n2w 1));rewrite Cap;discriminate.
Qed.

Lemma YakX {F}(s:state 64 F)ev rec tail l:
YtQ s ->YaK s ev rec tail ->xinv ev rec tail l s ->
YSa s ev tail /\Yj s l 16<>panSem.Word(n2w 1).
Proof.
intros Order Chain(_ & ((tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(q & data & n & cap & Slot & (Data & _) & _) & _) & _) & _ & L).
destruct(Order ev rec tail Chain)as(Big & _ & Older).
split.
- intros h d c A B C Small Low p r b len I R;right.
exact(Older d(8*c) (or_intror(ex_intro _ h(ex_intro _ c(conj A(conj B(conj C(conj Small(conj Low eq_refl))))))))
p r I b len(or_introl R)).
- rewrite L in Slot;injection Slot as <-;exact(Big l data L Data).
Qed.

Lemma YdKC {F}(s t:state 64 F)frames:
packet_order s frames ->
(forall p r,List.In(p,r)frames ->Yal3 s p ->Yal3 t p) ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
packet_order t frames.
Proof.
induction frames as[|[e c]tl IH];[intros;exact Logic.I|].
intros(Big & Old & Before)Next Back;split;[exact(Next e c(or_introl eq_refl)Big)|].
split.
- exact(IH Old(fun p r I=>Next p r(or_intror I))(fun p r I=>Back p r(or_intror I))).
- intros b len A p r I a n B;exact(Before b len(Back e c(or_introl eq_refl)b len A)
p r I a n(Back p r(or_intror I)a n B)).
Qed.

Lemma Yeaz {F}(s t:state 64 F)ev parent previous:
YoX s t ev ->YG parent ->w2n ev+280<=w2n previous ->
Ycp s parent previous ->Yal3 s parent ->Yal3 t parent.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)Big h d Name Data Cap.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in Name by lia;rewrite L in Name;injection Name as <-.
rewrite High in Data,Cap by lia;exact(Big l d L Data Cap).
Qed.

Lemma YdQd {F}(s t:state 64 F)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->YtQ s ->Ya0 t ev rec ->YdV s t ev rec ->
(Yal3 s ev ->Yal3 t ev) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/
forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b) ->
YtQ t.
Proof.
intros Current N Full Old(Et & Ct & _)Obs Big Advance e top rest(E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _ C
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct(Old ev rec tail Current)as(Ample & Prior & Before).
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len).
{ intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(YZX s t ev p r High Fr Above(Full p r I)). }
split;[exact(Big Ample)|];split.
- refine(YdKC s t tail Prior _ Back).
intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(Yeaz s t ev p r High Fr Above(Full p r I)).
- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|exact(Fresh p r I a n Back)].
Qed.

Lemma YD6 {F}(s t:state 64 F):
Yl t=Yl s ->YtQ s ->YtQ t.
Proof.
intros Eq Old ev rec tail(E & R & Ch).
rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)in E,R.
pose proof(Yim t s ev rec _(eq_sym(f_equal(@memory 64 _)Eq))Ch)as Chain.
refine(YdKC s t _(Old ev rec tail(conj E(conj R Chain)))_ _).
- intros p r I Big;change(Yal3(Yl t)p);rewrite Eq;exact Big.
- intros p r I b n A;change(YcJ(Yl s)p b n);rewrite <-Eq;exact A.
Qed.

Lemma YcHs {F}(s t:state 64 F)ev rec:
YD s ev ->YD t ev ->YG ev ->Ycp s ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
Yal3 s ev ->Yal3 t ev.
Proof.
intros A B Fr Full Keep Big.
assert(Unique:forall e,YD t e ->e=ev)by(intros e E;unfold YD in B,E;rewrite B in E;now injection E).
refine(YaML s t ev rec A Unique _ Fr Full Keep ev B).
intros e E;unfold YD in A,E;rewrite A in E;injection E as <-;exact Big.
Qed.
End QqV.

Module Q3O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qma QbGK QLW QbOA Qax2 QbDe QbJ6 Q1l QL4 QY Qgw Qia Qjf Qfq QeJ QaK QZ Qf7 Qcc QaE QQ QbS Qbp QqM QcO Qagj Qcf QauL QGU Qni QjA QN Q8x Qkf Qbh Qjp Qad QnQ Qae.
Import Qt3 QK1 Qjz Qaq QhE.
Import QoU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

 
Definition YLx {T}(x:state 64 T)(Q:word 64->N->Prop):=
forall ev rec tail,YaK x ev rec tail ->
forall p r,List.In(p,r)((ev,rec)::tail) ->
forall b len,YcJ x p b len ->Q b len.

Definition Yaup(msg b:word 64) (_:N):=w2n msg+176<=w2n b.

Lemma YbvF(s t:S)ev rec tail root stack PropertyOfSegment:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->YLx s PropertyOfSegment ->
Ya0 t ev rec ->YdV s t ev rec ->
(forall b len,YcJ t ev b len ->PropertyOfSegment b len) ->YLx t PropertyOfSegment.
Proof.
intros Current N Full Old(Et & Ct & _)Obs Advance e top rest(E & R & Chain).
pose proof(proj2(proj2 Current))as C.
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _ C
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
intros p r[Pair|I].
- injection Pair as <- <-;exact Advance.
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
intros b len Alloc;exact(Old ev rec tail Current p r(or_intror I)b len
(YZX s t ev p r High Fr Above(Full p r I)b len Alloc)).
Qed.

Import QqV.
Definition Y8l(s:S)Q:=YLx s Q /\YtQ s.

Lemma YdI5(s t:S)ev rec tail root stack Q:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->Y8l s Q ->Ya0 t ev rec ->YdV s t ev rec ->
(Yal3 s ev ->Yal3 t ev) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len) ->
Y8l t Q.
Proof.
intros C N Tl(Old & Order)St Obs Cap Back.
split.
- refine(YbvF s t ev rec tail root stack Q C N Tl Old St Obs _).
intros b len A;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(Back b len A)).
- exact(YdQd s t ev rec tail root stack C N Tl Order St Obs Cap
(fun b len A=>or_introl(Back b len A))).
Qed.

Lemma Yj0Z(s t:S)ev rec tail root stack l(op:word 8)hp PropertyOfSegment:
Yo s hp ->w2n hp<=w2n Yy ->
Ypr(w2n op)=true ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(Yz,s)=(None,t) ->YaK s ev rec tail ->
Y8l s PropertyOfSegment ->xinv ev rec tail l t /\YdV s t ev rec /\Y8l t PropertyOfSegment.
Proof.
intros H Max Check Fetch M N X Run Chain Old.
pose proof(proj1 X)as Exec.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(Yef s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(Xt & Del).
destruct(YaVk s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
split;[exact Xt|split;[exact Obs|]].
refine(YdI5 s t ev rec tail root stack PropertyOfSegment Chain N(proj1(proj2(proj1(proj2 X))))Old(proj1 End)Obs _ _).
- intros Big h d P D Cap;destruct(Logs h d 1 P D Cap)as(A & B & K);exact(Big h d A B K).
- intros b len Item.
destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma Yj1L(en out:S)root stack ev rec tail l(op:word 8)hp PropertyOfSegment:
Yo en hp ->w2n hp<=w2n Yy ->
(YtJ en op \/Ytl en op) ->
eval en Yan=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(Yz,en)=(None,out) ->YaK en ev rec tail ->
Y8l en PropertyOfSegment ->xinv ev rec tail l out /\YdV en out ev rec /\Y8l out PropertyOfSegment.
Proof.
intros Hp Hi Short Fetch M N Live Call Chain Old.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(Ycz en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
change(w2n hp<=scratchStart)in Hi.
destruct(YaKY en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YbYd en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YcaU en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YdIK ev rec i Fe Gap I);now apply Cells. }
assert(Bank:Ydo en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YD in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(YatK en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,YdW en ev a ->memory out a=memory en a).
{ intros a A;destruct(YxU en ev rec hp a(Yev en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(Yae4 ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
{ split;[exact Wo|split].
2:{ split;[intros b c B C;apply Pl;[rewrite <- (Fields 8)by auto;exact B|rewrite <- (Fields 232)by auto;exact C]|rewrite Fields by auto;exact L88]. }
apply(YQP en out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- exact Own.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite Yq in A by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia].
- intros p r b len I Rs x Cw.
destruct(YF1 en p r b len x(Yev en p r(Tl p r I))Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-;apply W;lia. }
split;[exact Obs|].
exact(YdI5 en out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs
(YcHs en out ev rec Ev(proj1(proj1 Wo))Fe Act(fun a A _=>Own a A))
(YbBR en out ev rec Act Own)).
Qed.

Import QI4 QcaP QRg Qsg QJ QG Qer Qd6.
Local Opaque YvU YcE.

Lemma Ygy9(s t:S)ev rec tail root stack l PropertyOfSegment:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Y8l s PropertyOfSegment ->Ydo s t ev rec ->
(forall a,YdW s ev a ->memory t a=memory s a) ->
Y8l t PropertyOfSegment.
Proof.
intros C N(_ & (Act & Tl & _) & _)Old(Exec & Obs)Keep.
destruct(YaJ _ _ _ N)as((Fr & _) & _).
exact(YdI5 s t ev rec tail root stack PropertyOfSegment C N Tl Old(proj1 Exec)Obs
(YcHs s t ev rec(proj1 C) (proj1(proj1 Exec))Fr Act(fun a A _=>Keep a A))
(YbBR s t ev rec Act Keep)).
Qed.

Theorem YcuJ input ctxt s0 k(s t:S)root stack ev rec tail(op:word 8)hp l PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yer s op ->eval s Yan=Some(ValWord(w2w op)) ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Yo s hp ->w2n hp<=w2n Yy ->YaK s ev rec tail ->
evaluate(Yz,s)=(None,t) ->Y8l s PropertyOfSegment ->xinv ev rec tail l t /\YdV s t ev rec /\Y8l t PropertyOfSegment.
Proof.
intros D start Site Price Fetch M N X Hp Hi C Call Old.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(B:Ypr(w2n op)=true ->xinv ev rec tail l t /\YdV s t ev rec /\Y8l t PropertyOfSegment)
by(intro Test;exact(Yj0Z s t ev rec tail root stack l op hp PropertyOfSegment Hp Hi Test Fetch M N X Call C Old)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[[cond Jump]|[ex E]]]]]]|Short].
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check.
- apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push.
- apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap.
- change(eval s Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite LoadOp in Fetch.
split;[exact(YefM input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)|].
split;[exact(proj2(Yamj input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call))|].
exact(Ygy9 s t ev rec tail root stack l PropertyOfSegment C N X Old
(Yamj input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call)
(YefL input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call)).
- change(eval s Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Jump in Fetch.
split;[exact(YeC5 cond s t root stack ev rec tail l Fetch M N X Call)|].
split;[exact(proj2(Yaj2 cond s t ev rec Fetch M Fr Gap(proj1 X)Call))|].
exact(Ygy9 s t ev rec tail root stack l PropertyOfSegment C N X Old
(Yaj2 cond s t ev rec Fetch M Fr Gap(proj1 X)Call)
(YeC4 cond s t root stack ev rec tail l Fetch M N X Call)).
- apply B;rewrite E;destruct ex;reflexivity.
- exact(Yj1L s t root stack ev rec tail l op hp PropertyOfSegment Hp Hi Short Fetch M N X Call C Old).
Qed.
End Q3O.

Module Qmz.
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
Import Qkh QGm Q8w QoU Qcc Qcy Qxg Q3O QGU QTj QeX QcY QaR.
Open Scope N_scope.
Import ListNotations.

 
Definition Yrv {F}(x:state 64 F)bs tx msg fence first:=
exists owns,YZ x bs tx msg fence first owns /\
YLx x owns.

Lemma YgyU {F}(head:state 64 F)bs tx msg fence first owns:
YmQ(YcY head) ->YHx head ->
YZ(YcY head)bs tx msg fence first owns ->
Yrv(YcY head)bs tx msg fence first.
Proof.
intros Root Fields Rt;exists owns;split;[exact Rt|].
intros ev rec tail Chain p r I b len Item.
 
pose proof(YbNq head b Root Fields ev rec tail Chain p r I b len Item);lia.
Qed.

Lemma YeOZ {F}(x y:state 64 F)bs tx msg fence first:
Yrv x bs tx msg fence first ->
YeG x y bs tx msg fence first ->
(forall Q:word 64->N->Prop,YLx x Q ->YLx y Q) ->
Yrv y bs tx msg fence first.
Proof.
intros(owns & Rt & Old)Move Keep.
destruct(Move owns Rt)as(more & R & Sub).
exists more;split;[exact R|].
intros ev rec tail Chain p r I b len Item.
exact(Sub b len(Keep owns Old ev rec tail Chain p r I b len Item)).
Qed.

Theorem Yir {F}(start x:state 64 F)bs tx msg fence first:
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->
YuN start x bs tx msg fence first /\
forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
Yjs x bs tx msg fence first p.
Proof.
intros Full Floor(owns & R & All).
split.
- split;[exact Full|];intros ev rec tail C;exists owns;split;[exact R|].
intros p r I b len D.
exact(conj(All ev rec tail C p r I b len(or_introl D))
(Floor ev rec tail C p r I b len(or_introl D))).
- intros ev rec tail C p r I l data cap Slot Data Size Small Low.
assert(Item:YcJ x p data(8*cap)).
{ right;exists l,cap;exact(conj Slot(conj Data(conj Size(conj Small(conj Low eq_refl))))). }
split;[exact(Floor ev rec tail C p r I data _ Item)|].
exists owns;exact(conj R(All ev rec tail C p r I data _ Item)).
Qed.
End Qmz.

Module Qcb0.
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
Import QaA QalQ QasL Qas QdI Qv2 QaKA QaD Qj8 QQ QbW Qi8 QaR QN QaO Qad QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YiWL {F}(x:state 64 F)tx log b len:
Ybtq x log b len ->YEC x tx log b len.
Proof.
intros(h & items & count & _ & _ & _ & N & Gr & _ & Cover & _)cnt i hp r E Lt Slot H Ready _.
rewrite N in E;injection E as <-.
pose proof(Cover i _ Lt Slot)as Inside;apply in_map_iff in Inside as(q & A & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(Ya6 x h hp q r Rq Ready A));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.

Lemma YkHA {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
Yrm last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links(Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv)W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(Yak2 en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt & items & Next).
exists cnt,prior,items;exact Next.
Qed.

Lemma YdRI {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first owns b len:
Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
YZ x bs tx msg fence first owns ->owns b len ->
YEC x tx log b len ->YHF x y log ->YEC y tx log b len.
Proof.
intros(rn & prior & items & Live)Rt O Sep Group.
pose proof(YaSg x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn(ex_intro _ items Live))Rt O Sep
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Low & Size & End).
apply YiWL;refine(proj1(Group b len(fun _=>False)Low Size _ G)).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H as <-.
Qed.
End Qcb0.

Module Q4w.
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
Import QgD QalQ QasL Qpa Qas Qep QdI QQO Qv2 QZ Qap Qf7 Qcc Qj8 QQ Qac Qabi Qmz Qcb0 QeX QjA Qi8 QN Qad QcC Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition YPB {F}(x:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first:Prop:=
(exists address,Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)frames ->forall b len,Yef x p b len ->YEC x tx log b len).

Lemma Yb5Y {F}(x mid ep en:state 64 F)child rec frames bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YaK x child rec frames ->Yrv x bs tx msg fence first ->
(forall p q,List.In(p,q)frames ->YG p) ->YxP x frames ->
Yau x ->YbH bs tx log bo arr floor ->
Yl mid=Yl x ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
YPB x frames bs pl rows n bo arr tx log buf msg fence first ->
YPB en frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M C(owns & Rt & Seg)Frames Pack Links Bounds Mid Call End((address & Live) & Sep).
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
assert(Path:exists e last,Yl e=Yl x /\witer journal_guard journal_body e last /\Yl en=Yl last).
{ destruct(Y7I mid ep(proj1 Mm)Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- exists mid,mid;exact(conj Mid(conj(wi0 _ _ mid)(eq_trans End Eq))).
- exists e,last;split;[now rewrite Fe,Mid|split;[exact W|now rewrite End,Fl]]. }
destruct Path as(e & last & Xe & W & Ye).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Yb8 x e Xe Links)as Le.
pose proof(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Re.
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)
as(_ & _ & H & _ & Groups).
split.
- exists address;exact(Y6v last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ye
(YkHA e last bs pl rows n bo arr tx log buf address msg fence first floor Me Le Bounds Re W)).
- pose proof(proj1(Yn3 x e en(Ymc x e Xe)(Yn3 e last en H(Ymc last en Ye))))as High.
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & nodes & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:Yef x p b len).
{ refine(YAS x en p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
refine(YdRI x en bs pl rows n bo arr tx log buf address msg fence first owns b len Live Rt
(Seg child rec _ C p q(or_intror I)b len(or_introl Back)) (Sep p q I b len Back)_).
apply(Yaba x last en log Ye).
intros base size extra Low Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n base+size<=w2n h).
{ intros h Ptr;apply Fit;unfold Yo in Ptr;now rewrite(f_equal globals Xe:globals e=globals x)in Ptr. }
destruct(Groups base size extra Low Size Bound(QalQ.Ybr9 x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros a Cell;rewrite(Keep a Cell);now rewrite(f_equal memory Xe:memory e=memory x)].
Qed.
End Q4w.

Module QlB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QY QrT Qgf Qbn QeR QbA QaG QN Qaz QaO Qbm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

 
Lemma Yaye {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall spec,List.In spec message_access_rows ->
w2n bs<=w2n(Y8(memory s)msg(record_offset spec)).
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)spec In.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Ybg s msg message_access_rows warm spec Warm In)as(pr & actual & po & Eq & Slot & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
destruct Slot as(_ & Cell);unfold Yj in Cell;unfold Y8;rewrite Cell;cbn[theWord].
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];
change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia.
Qed.

Definition Yqc {F}(s:state 64 F):=
exists bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
YfC s tx(YE bs) /\YbS s bs tx.

Lemma Yiw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yqc s ->Yee s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R(bs' & tx' & B & T & Rest).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
split;[exact(conj R Rest)|split].
- exact(Yaye s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yaye s bs pl rows n bo arr tx log builder msg fence first R(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End QlB.

Module QdFt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import Qu7 Ql2 QeH Qah Qba.
Import QGG QC5 Qx8 Qav.
Import QaLe QwO.
Theorem YhuO {F}(s t:state 64 F)(block:bool)bs tx hp target addr b len x:
Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
Yaj s(if block then bs else tx)(if block then 72 else 8)(Yv target) ->
Ybb s hp target ->Yat(fun c k=>c=b /\k=len)target ->
mapped s ->Ya s(strlit "addr")addr ->evaluate(Y44 block,s)=(None,t) ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->YA b len x ->memory t x=memory s x.
Proof.
intros Hp Fit Ts Bs Slot Ready Sep M Addr Run Low Len End Cell.
set(kind:=if block then BlockRead else TransactionRead).
assert(Dest:eval s(YC5 kind)=Some(ValWord(Yv target))).
{ destruct block;[exact(YAZ s "bs" bs 72 _ Bs Slot)|exact(YAZ s "ts" tx 8 _ Ts Slot)]. }
change(evaluate(YC3 kind(Var Local(strlit "addr"))(panLang.Const(n2w 1)),s)=(None,t))in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 kind;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Entry:Yl en=Yl s)by reflexivity.
assert(Tab:Ya en(strlit "t")(Yv target))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
assert(Able:Ybb en hp target).
{ destruct Ready as(L & W & Wide & Rep);refine(conj L(conj W(conj Wide _))).
apply(Ylh s en hp hp _ _ _(table_lanes target)_ Rep(N.le_refl _)W eq_refl);[reflexivity|reflexivity|intros;reflexivity]. }
change(memory last x=memory en x);apply(YF4 en last hp target addr(n2w 1)v x Able Hp Fit M Tab K V Eval).
exists b,len;exact(conj Low(conj Len(conj End(conj(proj1(YeZ _ _)Sep b len(conj eq_refl eq_refl))Cell)))).
Qed.
End QdFt.

Module Qcb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdFt QaA QJf QjB Qbgf Qh0 QvN Qbb QatJ QT QU Qt5 QQ QaU5 Qac QaG QN Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import SourceSemantics.
Lemma YeNx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds)Addr Run a Low High.
destruct(Ybg _ _ _ _ YaC Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & Slot & _ & Str).
assert(Q:List.In q((old++fresh)++warm)).
{ apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt. }
destruct(Items q Q)as(Ready & Clear).
assert(Own:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;do 5 right;auto. }
destruct(Bounds _ _ Own)as(A & B & C).
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(YbjZ _ _ _ _ End)).
refine(YhuO s mid true bs tx hp q addr(n2w 88)(w2n bs+80-88)a H Lim Ts Bs Slot Ready _ M Addr Mark A B C _).
- intros b len d size(-> & ->)Seg;exact(Clear _ _ _ _ Own Seg).
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem YdJr {F}(s mark marked before:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first addr v:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->mapped mark ->Yl mark=Yl s ->Ya mark(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return v),marked) ->
Yl before=Yl marked ->
YbB before ws item kb bs pl rows n bo arr tx log builder msg fence first ->
exists lo hi,88<=lo /\hi<=w2n ws /\Y1N before ws lo hi.
Proof.
intros C Placed M Entry A Run Next Cb.
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcD s mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry C)
as(_ & _ & _ & hp & o & f & w & Lay & _);exists hp,o,f,w;exact Lay. }
pose proof(YeNx mark marked bs pl rows n bo arr tx log builder msg fence first addr v M R A Run)as Keep.
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
assert(P:Yb7 before ws bs).
{ apply(YgX s before ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory s). }
destruct P as(lo & hi & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
destruct Cb as((top & _ & _ & _ & _ & Ready) & _ & _ & hp & o & f & w & (H & _ & Limit & BT & TF & FM & MF & FH & Bs & _) & _).
assert(Block:Yul before ws bs lo hi).
{ refine(YbeU before before ws bs lo hi bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
exists lo,hi;exact(conj Min(conj(proj2(proj2(proj2 Block)))(YcgH before ws bs lo hi Block))).
Qed.
End Qcb1.

Module Qcb2.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbS1 Qbgh QgF QbR QSM Qau QaK QaU Qaj Qnz Qbk QQ QaDk QcGC Qai QcL QaU5 QXN QJ Qcn Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YecG:=outside_names(map strlit["process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).

Example dispatch_after_output_checked:
forallb(cut_entry Yid Ya5v YecG)(functions guestAst)=true /\
Ye0 Yid Ya5v YecG QG.entry_call=true /\
Ye0 Yid Ya5v YecG Yz=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ydsv input ctxt s0 k sys s lower ws lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->lower<=clock s ->
88<=lo ->hi<=w2n ws ->Y1N s ws lo hi ->YakV s ws.
Proof.
intros D start main Sys At U P Work Time Lo High Forest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct dispatch_after_output_checked as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Sys)as(q & out & Mark & Init & Before).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Init Mark)as Member.
destruct block_output_dominates_messages as(_ & _ & _ & Unique & _).
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Before At)as Path.
split.
- refine(YkX YcbX start s Yck lower(proj1 ProofBatch0093.QbS1.YaDp)(proj2 ProofBatch0093.QbS1.YaDp)
eq_refl eq_refl _ _ _ M Base U P _(Yn _ _ _ _ _ _ Sys At)Time).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
+ vm_compute;reflexivity.
- split;[exact(Yc0o start out s Yaq Yck M Base eq_refl Init Path)|].
destruct(YeNQ start out Yaq Yck s M Base eq_refl Init Path)
as(root & hash & nib & T & H & K & Low & End).
destruct Work as(_ & _ & _ & n & Kn & Fit).
pose proof(eq_trans(eq_sym K)(eq_trans(YafL input ctxt s0 k sys Yck s D Sys At)Kn))as E;injection E as <-.
exists lo,hi,root,hash;split;[exact Forest|].
split;[exact T|split;[exact H|]].
unfold sourceBase in Low;lia.
Qed.
End Qcb2.

Module QcLc.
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
Import QaA QcH QjB Q84 QbeH Qb9 QT QU Qb9P QQ Qac Qag QbW QaHD QaBp Qh5 Qe0 QaR Qar Qad.
Open Scope N_scope.

Lemma YcKs {F}(s t:state 64 F)msg:
Yl t=Yl s ->forall watch,Yafj s msg watch ->Yafj t msg watch.
Proof.
intros E watch(bs & tx & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
exists bs,tx,f,i,X,b,n;refine(conj Low(conj(Ya1 s t bs tx msg f i E X Rt)
(conj O(conj High(conj Cell _))))).
intros hp ws item W;apply(Clear hp ws item).
exact(cache_transfer t s hp ws item(eq_sym(f_equal(@Yx _)E))
(eq_sym(f_equal(@memaddrs 64 _)E))(eq_sym(f_equal(@be 64 _)E))W).
Qed.

 
Lemma YfyW {F}(s t:state 64 F)bs tx msg fence first ws item next:
(exists Y,YZ s bs tx msg fence first Y) ->
YaA s ws item ->YaA t ws next ->
Yb1 s t bs tx msg fence first ->
(forall hp,Yo s hp ->forall b len,
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
Yat(Y6Z b len)item ->Yat(Y6Z b len)next) ->
forall watch,Yafj s msg watch ->Yafj t msg watch.
Proof.
intros(Y & hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & B & T & _)
(old & Ptr & _ & _ & _ & C) (top & _ & _ & _ & _ & K & (_ & Sl) & _ & _ & V & Size & Str & Ready)
Move Next watch(bs0 & tx0 & f & i & X & b & n & Low & Rt & O & High & Cell & Clear).
destruct Rt as(h & os & fs & ws0 & P & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Rest).
rewrite B in Bs;injection Bs as <-;rewrite T in Ts;injection Ts as <-.
unfold Yo in H,P;rewrite H in P;injection P as <-.
assert(R:YZ s bs tx msg fence first X).
{ exists hp,os,fs,ws0;do 10(split;[assumption|]);exact Rest. }
exists bs,tx,fence,first,X,b,n;refine(conj Low(conj(Move X R)(conj O(conj High(conj Cell _))))).
intros stop w q(K' & (_ & Sl') & _ & _ & V' & Size' & Str' & Ready').
rewrite K in K';injection K' as <-.
assert(E:q=next).
{ refine(Ya6 t stop top q next
(conj V'(conj Size'(conj Str'(YJM _ _ _ _ _ _ Ready'))))
(conj V(conj Size(conj Str(YJM _ _ _ _ _ _ Ready))))_).
congruence. }
subst q.
destruct Rest as(_ & _ & _ & _ & _ & Fit).
destruct(Fit b n O)as(L & Len & End).
exact(Next hp H b n L Len End(Clear old ws item C)).
Qed.

Lemma YhTd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item kb addr rv:
mapped s ->Ygi s bs addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first ->
forall watch,Yafj s msg watch ->Yafj t msg watch.
Proof.
intros M Ready K Run(Live & _ & _ & h & o & f & w & Lay & _)Post.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(RM:YZ s bs tx msg fence first base)by(exists h,o,f,w;exact Lay).
refine(YfyW s t bs tx msg fence first ws item item(ex_intro _ base RM)Live
(proj1 Post)_(fun _ _ _ _ _ _ _ A=>A)).
intros X Rx.
set(O:=fun b len=>base b len \/X b len).
pose proof(YhY s bs tx msg fence first base X RM Rx)as Tables.
apply(Yd4 t bs tx msg fence first O X(fun b len P=>or_intror P)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YcxK s t bs tx msg fence first addr rv O M Ready K Run Tables BsR TxR MsgR)).
Qed.
End QcLc.

Module QbTT.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qbx QaKE QbJX Qbgh QbOC QbJY Qcaa Qctc Qah QSM Qau Qan QaK Qaj QbY QQ Qab Qai QcL QaU5 QXN QJ Qcn Qac Qaff Qcm Qaa QN Qaq Qar QG Qanc QaAi QbaX Qad Qaw Qae QcX.
Import Qck5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YfRa input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys YSM s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->w2n hp<=w2n Yy ->YbR s hp ws item ->
evaluate(YSM,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists h,Yo t h /\YbR t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yhk YSM s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Ptr|].
refine(YbSG s t hp top ws item C Grow Dom Byte
(Yao _ _(proj1 ProofBatch0093.QbJY.ws_frame)(YSM,s)Code(proj2 ProofBatch0093.QbJY.ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor & _ & _ & nib & K & Low).
pose proof(YafL input ctxt s0 k sys YSM s D Sys At)as Eq.
destruct C as(_ & _ & _ & End & Ready).
assert(Range:w2n ws<=w2n a /\w2n a+8<=w2n hp).
{ unfold YA in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Yc1 s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Yc1 s hp item b n Ready Seg);lia. }
exact(YffF start s t ret nib hp a lower M(Yad _ _ _ D)Root U P H Limit
(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.

Theorem Yiw7 input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys Yxk s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->YbR s hp ws item ->
YaL s hp fp sp ->YbK hp fp sp ->
YbY s Yc3 Yc2 YF ->
Y1N s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yxk,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\Yat owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcEj s t ret(proj1 Ms)Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yepq input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yv3 s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(Yv3 z t h ws item Done Cz)Sep)].
- assert(Ae:Y7 e).
{ refine(YkX Yafi start e Yvb lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M(Yad _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y6R _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(Yc1 s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YeUk s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yv3 z e h ws item Entry Cz))))
Sep Bounds Call)as(top & next & Hy & Grow & Cy & Away & _).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(YfRa input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yv3 y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(Yv3 last t fin ws next Exit Cf)Away)].
Qed.

Theorem Ydsn input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yz in
reached QG.entry_call start main sys ->reached main sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->Yo s hp ->YbR s hp ws item ->
YakV s ws ->Yat owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\YbR t top ws next /\Yat owns next /\
(forall base len a,owns base len ->YA base len a ->
w2n YF<=w2n a ->
(forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->
memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH)Sep Bounds Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(YafL input ctxt s0 k sys Yck s D Sys At)as Eq.
destruct(Y8W _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached Yck s Yxk e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y6R _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y1N e ws lo hi).
{ apply(Yb7m s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yiw7 input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(Yv3 s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(Yv3 z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal(@memory 64 _)Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(Yck,s))))by(rewrite Run;exact Time).
refine(Yeps input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H
(proj1(proj2 O)) (eq_trans Eq K)Floor(Low nib(eq_trans Eq K))_
(Yeo9 input ctxt s0 k sys s hp ws item lower owns D Sys At U P H(proj1(proj2 O))Work WC Sep End)
Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End QbTT.

Module QbY2.
Import QcLc QaHD QaBp Qb9 QaA.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK QjB Qos Qh0 Qbx QY QlC QcX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition read_segments bs tx msg(tables:list table_instance) (b:word 64)(len:N):=
(b=bs /\len=80) \/ (b=tx /\len=72) \/ (b=msg /\len=176) \/
exists r,List.In r tables /\YV r b len.

Definition Ye03 bs tx msg kb tables b len:=
read_segments bs tx msg tables b len \/ (b=YE bs /\len=64) \/ (b=kb /\len=32).

Theorem Yepp input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Ye03 bs tx msg kb tables in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n msg ->Yah bs tx ->
YaA s ws item ->Yamg ws item bs ->
(forall b len,YnD ws item b len ->YS b len kb 32) ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yat(YnD ws item)r) ->
YakV s ws ->YsB bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall watch,Yafj s msg watch ->Yafj t msg watch) /\
exists next,YsB bs tx msg next /\
(Yb7 s ws bs ->Yb7 t ws bs) /\
YbB t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order(h & Ptr & _ & _ & Min & WC)Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Group & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(YafL input ctxt s0 fuel sys Yck s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->
w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]];try solve[lia].
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(Ycu s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Order;intros b len[I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:Yat X item).
{ intros b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & In & Part)]]].
+ destruct(proj1(Loc c k Seg));destruct Order;unfold YS;lia.
+ exact(proj1(proj2(Loc c k Seg))).
+ exact(proj2(proj2(Loc c k Seg))).
+ destruct(Sep r In c k b len(or_intror Seg)Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_ & (_ & Slot) & _ & Span0 & Ready0).
pose proof(proj2(Yc1 s hp item(Yv item)88 Ready0(or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws /\len=w2n(Yv item)-w2n ws) \/
(b=bs /\len=w2n(YE bs)+64-w2n bs)).
assert(Hold:Yat hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(Ytb s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold YS;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\Yat(Y6Z b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L & W & E);refine(conj L(conj W(conj E _))).
intros u m c k(-> & ->)Seg;exact(Hold b len c k I Seg). }
destruct(Ydsn input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader
(fun b len c k I=>proj2(proj2(proj2 I))b len c k(conj eq_refl eq_refl))
(fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I)))))Run Time)
as(stop & next & Top & Ready & AllSep & AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:Yat X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.QaLN.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yck,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhk Yck s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold Yo in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(LayoutKeep:forall a,YhQ bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a[C|[C|[C|(r & b & len & I & Sg & C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(YfyW s t bs tx msg fence first ws item next _
(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC)))))
(ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready)))))
(YXT s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte LayoutKeep)_).
- exists(YR bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size(-> & ->)Seg.
unfold Yo in P0;rewrite H in P0;injection P0 as <-.
exact(AllSep b len d size(conj L(conj Width(conj End Disj)))Seg). }
exists next;split.
- intros c k Sg;split.
+ pose proof(Protected bs(w2n(YE bs)+64-w2n bs)c k(or_intror(or_intror(conj eq_refl eq_refl)))Sg)as Zone.
unfold YS in Zone;destruct Order;lia.
+ split.
* apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
* apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo & hi & Minimum & Placed).
exists lo,hi;split;[exact Minimum|].
apply(Yrp s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws(w2n(Yv item)-w2n ws)a(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _).
- unfold YA;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+ intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+ split.
* intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
* exists stop,old,fresh,warm;split.
-- apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.

Theorem YiwG input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Ye03 bs tx msg kb tables in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n msg ->Yah bs tx ->
YaA s ws item ->Yamg ws item bs ->
(forall b len,YnD ws item b len ->YS b len kb 32) ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yat(YnD ws item)r) ->
YakV s ws ->YsB bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YblA start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(Yepp input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_ & next & Gaps & _ & Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _(conj Cache Order)))).
intros b len c k(-> & ->)Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End QbY2.

Module Qao3.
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
Import QJf QjB Qan5 Qa24 QaMY QaBW QaYO QaWS Qiw QY QT QU QaK Qap Qj9 QdN QQ Qa6 QlT Qsk Q0P Qab QXN Qaf Qao QJ Qcn Qac QaUI QavB QaBp QN Qar Qa3 Qaz Qby Qeu Qae.
Import Qcb1 QaKL Qh0 QvN Qaa Qaq Q8L QaU5 Qcb2 QbY2 QaW Qaj Qai QG.
Import Q84 QbeG.
Import QgK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yblz {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt:
mapped h ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 h ws bs ->w2n kb+128<=w2n ws ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
p=Yh guestFn_get_storage_original /\
let c:=set_locals ls(dec_clock x)in
Yb7 c ws bs /\YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Ygi c bs target /\Ya c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(YeXq h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)
as(Slab & Cx & Keys & Shape & _).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
split;[reflexivity|].
split.
{ refine(YgX h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia)H). }
split;[exact(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(Yhx x c bs target eq_refl(Keys target Key))Addr).
Qed.

Definition Yd0a {F}(start h:state 64 F)msg:=
exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,
w2n ws<=w2n bs /\Yba start ws /\
YsB bs tx msg cache /\
Yb7 h ws bs /\w2n kb+128<=w2n ws /\
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b /\
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\YG ev /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb /\
Yah bs tx /\
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) /\
YqB ev cm kb /\
Yj h ev 112=Word cm /\Yj h cm 32=Word target /\Ygi h bs target /\
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first.

Lemma YfLI {F}(start s t:state 64 F)msg:
Yl t=Yl s ->YblA start s msg false ->YblA start t msg false.
Proof.
intros E(ws & item & kb & bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & W & L & A & C & O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(YcD s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)O)))).
Qed.

Theorem YloL input ctxt s0 k lower sys h msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
mapped h ->Yd0a start h msg ->
forall site x args p ls rt f,lreach(Yh guestFn_op_sstore)h site x ->
YJ site f args ->QJ.entry_call x f args p ls rt ->
(f=strlit "get_storage_original" ->YblA start(set_locals ls(dec_clock x))msg true) /\
(f=strlit "get_storage" ->YblA start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ev & kb & a & b & ws & cache & cm & target &
WS & Work & Loc & Placed & PW & Links & Ev & Fr & Kb & K88 & Order & All & Safe & Ptr & Cell & Key & Cache)
site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:Yat(Yb8f msg)cache).
{ intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,
lreach(Yh guestFn_op_sstore)h site0 u ->YJ site0(strlit "get_storage_original")args0 ->
QJ.entry_call u(strlit "get_storage_original")args0 body ol ort ->
body=Yh guestFn_get_storage_original /\
let c:=set_locals ol(dec_clock u)in
Yb7 c ws bs /\YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Ygi c bs target /\Ya c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(Yblz h u bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia)Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_ & _ & C & K & Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & z & Visit & Called & Enter & Read & E).
refine(YfLI start z(set_locals ls(dec_clock x))msg ltac:(rewrite E;reflexivity)_).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> & Pc & C & K & Addr).
set(c:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(YYe _ h c z target value Hit(YN _ _(proj1 M)_ _ Hit)Addr Read)
as[Frame|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & B & AtWitness & Run & Exit)].
+ exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(YcD c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C)Order)))).
+ refine(YfLI start done_ z msg Exit _).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val
(YcD c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C)
(Yhx c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark)A Write)as Ck.
destruct(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)
as(Live & Gap & KB & hp & o & f & w & Lay & Apart).
pose proof(Yn _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(YaN _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(YdJr c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val
C Pc(path_mapped _ _ _ _ M AtMark)Entry A Write Next
(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))
as(lo & hi & Minimum & Bound & Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _(N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(Ydsv input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(YiwG input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first
hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88
ltac:(lia)Run(N.le_trans _ _ _ Cut Time)).
Qed.

Definition Yhdm {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
Yd0a start h msg /\
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yc4w(set_locals ls(dec_clock x))msg.

Theorem Ydyk input ctxt s0 k lower s ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,s))) ->
mapped s ->Yhdm start lower s ev rec msg ->Yd0j start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed & Write).
destruct(YloL input ctxt s0 k lower s h msg D Sys At U P Cut(path_mapped _ _ _ _ M At)Seed site x args body ls rt f Lex Here En)
as(Old & Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End Qao3.

Module QuC.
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
Import Qht QeH Qah Qau QaK QaU Qaj QcI Qdg Qnz QaD Qb4 Qbk Qa03 Qazr QQ Qc8 Qaf QJ QaG QN QG Qaz Qby Qa02 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YbqC input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yy ->
exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
w2n(YE bs)+64<=w2n log /\w2n bs+80<=w2n log /\w2n log+YH<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(YBd start st M(Yad _ _ _ D)Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:YjF(Ykk(w2n log+YH))st).
{ exists stop;split;[exact Pt|unfold Ykk;lia]. }
destruct(Yff0 st _ Cs Floor(YeAt input ctxt s0 k st D Visit)_ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-.
assert(Keep:forall key,Y3l key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yam _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(YlI _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.

Definition Yaic(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists bs pl rows n bo arr tx log builder msg fence first,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).

Theorem YccY input ctxt s0 k s ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
Yaic s ev rec ->Yffn s ev rec.
Proof.
intros D start Site(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YbqC input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))
as(l & H & Cap & _ & Before & After).
rewrite J in H;injection H as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End QuC.

Module QaEK.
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
Import Qi7 Qavl QhC Qbdq Qb9 Qao2 QCE Qiw QT Qan Qp7 Qnl QaD Qhk Qai Qao QJ QeR QaGz Qaa Qa3 QG.
Import Qas QbC8 QayB Qa9B QPb QaGd Qa6 Qbc QaR4 Qaz Qae.
Import QbJ2 Qatz QaFS QaBX QaCn Qce Qap QBT QQ QaBJ QN Qby Qac Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YBt {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin :=
Ydx0 x bs pl rows n bo arr tx log builder msg fence first kb(snd origin) /\
YdWK x bs tx msg fence first origin.

Theorem YbPP {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower
r site0 x0 args0:
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yah bs tx ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->YJ site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(Ycbz h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E((Ix & prior & address & lo & items & OK & Rows) & Q).
split.
+ split;[exact(YdD x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcK x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
ltac:(destruct Order;lia)After E Rows).
+ exact(YatI x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q).
- intros x y _(G & D & B & W) (Rows & Q).
exact(YaRH bs pl rows n bo arr tx log builder msg fence first kb origin x y
Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z[Prefix|Other]Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE Lex))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)
Lex Call Prefix En Body Ex(All site x Lex))as(Gl & Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(YaRH bs pl rows n bo arr tx log builder msg fence first kb origin x z
Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(Yuj ev a Fr Bad);lia.
Qed.
End QaEK.

Module Qatd.
Import QaBJ Qp7 QCE.
Import Qb9.
Import Qj9 QaUI Qck4.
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
Import QiD QJf QjB Qh0 QvN Q84 QeD Q8L QY QT QlJ QRi QaK QaE QGB Qhk Qj9 Qeg QlT QlB Qaf Qao QJ Qcn Qac Qao3 QaUI Qaa QN Qa3 QG Qeu.
Import QgK QaGz QhC Qan5 Qan QaD QQ Qap Qae Qab.
Import Qnl Qai QaR4 QaGe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Ycb1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Ykh s bs pl rows n bo arr tx log builder msg fence first.

Theorem YbFR input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
YD s ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
Yqc s ->Ycx bs tx msg fence first s ev ->
Ycb1 s bs pl rows n bo arr tx log builder msg fence first ->
Yd0a start h msg /\
exists kb cm target,YG ev /\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
YqB ev cm kb /\Yj h ev 112=Word cm /\Yj h cm 32=Word target /\
Ycv bs tx msg fence first h target.
Proof.
intros D start Site At E Ev(child & rec & a & b & Fr & Lo & Gap & Stack & L)
(bs0 & tx0 & B & T & Code & Reads)Target Head.
pose proof(proj1 Stack)as Ch;unfold YD in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:YdG s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Low & _ & BL & Kb & Fit).
rewrite Bs in BL;injection BL as <-.
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm & target & Ptr & Cell & Safe & Key).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St)_)).
split;[rewrite G;exact Kb|].
split;[change(w2n Yy)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(YfS bs tx msg fence first s h ev E Target)
as(p & value & P & C & KeyAt & _).
unfold Yj in P,C;rewrite Mem in P,C;unfold Yj in Ptr,Cell.
rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
unfold Yj;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(YnS s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))as Visit.
destruct(Ylm input ctxt s0 k s q u D Site Visit)as(other & Bo & Sk).
assert(C:code s=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
rewrite(YDW s u _ C Visit),Bs in Bo;injection Bo as <-;exact Sk.
- split;[exact Safe|].
split;[unfold Yj;rewrite Mem;exact Ptr|].
split;[unfold Yj;rewrite Mem;exact Cell|].
exact(conj(Yhx s h bs target E Key)(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.

Definition Yfbx {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
Ycb1 s bs pl rows n bo arr tx log builder msg fence first /\

forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(Yb4 h bs tx msg fence first target ->Yb4 x bs tx msg fence first target) /\
Ydx0 x bs pl rows n bo arr tx log builder msg fence first kb Gd /\
Yb1 h x bs tx msg fence first.

Definition Ygd0 {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
Yd0a start h msg /\
forall site args x body ls rt v z,
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->qbb s ev rec x ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yc4w(set_locals ls(dec_clock x))msg /\
(forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yb1 s(set_locals ls(dec_clock x))bs tx msg fence first ->
forall prior address lo items,Gd address items ->
Ybs x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Yg5n(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb watch) ->
Ycyd(set_locals ls(dec_clock x))msg watch).

Lemma YdJl {F}(start:state 64 F)lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
Ygd0 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
Yhdm start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read & Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.

Theorem YdsB input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YD s ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
Yqc s ->Ycx bs tx msg fence first s ev ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
mapped s ->w2n YF<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfbx start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->
Ygd0 start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L(Seed & Write)h At Frame.
destruct(YbFR input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At Frame Ev Warm Core Target Seed)as(Read & kb & cm & target & Fr & Name & Kb & Fit & Safe & Ptr & Cell & Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry & (Indexes & prior & address & lo & items & OK & Data) & Pass).
assert(Rows:Yg5f x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(YTt h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:YcL bs target \/Yb4 x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(Ye6G input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb
D(Qaa.Yn _ _ _ _ _ _ Site At)U P Low B L Lex Here En Body Qx Rows)as(Mode & Ready).
destruct(Ykzo h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first
Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary & Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(YeA s h _ bs tx msg fence first(Ya1 s h _ _ _ _ _ Frame)_).
exact(YeA h x _ bs tx msg fence first Pass(Ya1 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl)).
Qed.
End Qatd.

Module Qck8.
Import QaBJ.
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
Import QhC QbOX QaBF Qb9 Qbb Qp7 QaD Qj8 QaVX QdL QaEK QN QaO Qad Qae.
Import QGw QZ QbW QY Qbm QaT Qaq Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yk8T {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(origin:Yc9f F)stop prior address lo items hp old fresh warm:
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yo t stop ->aligned 3 stop ->w2n stop<=w2n Yy ->
(forall hp,Yo s hp ->w2n hp<=w2n stop) ->
snd origin address items ->
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall a,Y5W bs tx msg log(items++(old++fresh)++warm)a ->memory t a=memory s a) ->
(YBt s bs pl rows n bo arr tx log builder msg fence first kb origin ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb origin) /\
Yfe s t tx msg /\
Ybs t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow
OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(YclP s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items
Rows Lay After D B Names Bs Ts Frame P Al(conj Grow Limit))as Post.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r & b & len & I & Sg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_ & (_ & _ & _ & _ & _ & Rt & _) & _).
pose proof Lay as(_ & _ & Max & _ & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & Group & _).
refine(YbVm s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yj;apply Keep;right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya6 s hp hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros((Ix & _) & Q).
split.
- split.
+ destruct Ix as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ygg2 s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false
(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow D B Keep)as(As & Ar).
destruct(Ygg2 s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true
_ b Lay Bin ltac:(change(72+8<=80);lia)Sb Rb Grow D B Keep)as(Bs' & Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+ exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(YatI s t bs tx msg fence first origin
(YXT s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay P Al(conj Grow Limit)Bs Ts D B Keep)Q).
Qed.
End Qck8.

Module QaMo.
Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QYI QcH Q8L QaLN Qbzj Qbgh QcA Qah QSM Qau QaOF QaK Qaj QfE QdL QQ Qa6 Qab Qai QXN Qao QJ Qcn QavB QbTT Qcm Qaa Qbf QN Qaq Qar QG Qaz Qad.
Import QgK Qf3.
Import Qan QaBF Qp7 QaD Qj8 QbY2 Qck8 QaEK Qae.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition Y4q {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item(Gd:row_guard) :=
(forall b len,YV item b len ->YS log YH b len) /\
exists prior address lo inner,Gd address inner /\
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
forall r,List.In r inner ->Yat(YV item)r.

Definition Ye6J bs tx msg log tables b len :=
read_segments bs tx msg tables b len \/ (b=log /\len=YH).

Theorem Yk8R input ctxt s0 fuel sys s t lower ws item kb(target:Yc9f HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YaA s ws item ->YakV s ws ->
(exists prior address lo inner hp old fresh warm,snd target address inner /\
Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner /\
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
Yat(Ye6J bs tx msg log(inner++(old++fresh)++warm))item) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YBt s bs pl rows n bo arr tx log builder msg fence first kb target ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfe s t tx msg /\
(forall next,YaA t ws next ->
Y4q t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(h & Ptr & _ & _ & Min & WC)Reader
(prior & address & lo & inner & hp & old & fresh & warm & OK & Rows & Lay & Clear)Run Time.
set(tables:=inner++(old++fresh)++warm)in *.
set(X:=Ye6J bs tx msg log tables)in *.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H & Align & Limit & BT & TF & FM & MF & FH & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Sponge & _ & _ & nib & K & Space).
pose proof(YafL input ctxt s0 fuel sys Yck s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YH)with 16777216;change(YH)with 16777216 in After;lia. }
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base & _ & Stride & Ready) & _).
pose proof(Ycu s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YF)with 2701132496 in Sponge;lia. }
destruct(Ydsn input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop & next & Top & Ready & Away & Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as <-.
assert(Names:forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.QaLN.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yck,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yhk Yck s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q & Q & Span).
unfold Yo in Q;rewrite Top in Q;injection Q as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold YaEz;cbn[List.In];tauto. }
assert(Cells:forall a,Y5W bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as <-;lia. }
intros a[[C|[C|[C|(r & b & len & I & Sg & C)]]]|C].
+ apply(Frame bs 80 a);[left;left;auto|exact C].
+ apply(Frame tx 72 a);[left;right;left;auto|exact C].
+ apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+ apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+ apply(Frame log YH a);[right;auto|exact C].
}
destruct(Yk8T s t bs pl rows n bo arr tx log builder msg fence first kb target stop
prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al(proj2 Span)
ltac:(intros h0 P0;unfold Yo in P0;rewrite H in P0;injection P0 as <-;exact(proj1 Span))
OK Rows Lay Cells)as(Post & Records & RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:YaA t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log YH b len(or_intror(conj eq_refl eq_refl))Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End QaMo.

Module Qa1i.
Import QaBJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB Qa9B QPb QaJU Qatz QaMY QaBX QaCn QCE QaGd Qbge QT Qa2 QsA Qt5 Qp7 Qap Qij QaD QeP QdN QQ Qa6 Qab Qao Qac QaMo QaKL QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Ye3F {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(Gd:row_guard):
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
Y4q h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->
Y4q(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After(Log & prior & address & lo & items & OK & Rows & Sep)x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
Ybs u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z E(Name & R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YcK u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlA opcode h P Y3Z).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E & Ru).
apply(Move z(Yl z)eq_refl).
unfold Y3Z in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YIG h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E(All q u Visit))as(G & Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+ refine(Yx7 u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After(conj G(conj D(conj B _)))Ru).
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+ exact(Yaae u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb
Low ltac:(lia)Before After G D B Early Ru).
+ exact(YDo u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order)Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_ & Cu & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yv5)as ->.
set(en:=set_locals ls0(dec_clock u))in *.
split;[exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ ProofBatch0096.QaMY.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(YcxL en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb
Mu Fr E(All q u Visit) (Yh5 u en fl ev c d eq_refl Car)L Order
(YcD u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))
as(e & t & top & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & Exit).
pose proof(YDo u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
(proj1 Order)Gap After G D B W Ru)as Re.
exact(YcK t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit
(Ydeu e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(Yblf h x P site args(proj1 M)(Move h(Yl h)eq_refl(conj Ev Rows))Whole Lex Here)as(End & _).
exact(proj2(Move(Yl x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End Qa1i.

Module QaX4.
Import QaBJ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH QjB Qbgh Qp7 QaK QaD Qa6 Qai QXN QJ Qcn QaMo QgK QaEK QN Qaq Qar QG.
Import QGw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Yk8S input ctxt s0 fuel sys s t lower ws item kb(target:Yc9f HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start Yz sys ->reached Yz sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YsB bs tx msg item ->YakV s ws ->Yah bs tx ->
Y4q s bs pl rows n bo arr tx log builder msg fence first kb item(snd target) ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(YBt s bs pl rows n bo arr tx log builder msg fence first kb target ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb target) /\
Yfe s t tx msg /\
(forall next,YaA t ws next ->
Y4q t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(Live & _ & _ & hp & old & fresh & warm & Lay & Sep)
Loc Reader Order(Log & prior & address & lo & inner & OK & Rows & Inner)Run Time.
refine(Yk8R input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret
D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & Sg)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YS;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+ exact(YCx item r(Inner r In)b len c k Sg Seg).
+ destruct(Sep r In c k b len(or_intror Seg)Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End QaX4.

Module QdFu.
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
Import Qi7 Qavl QhC Qbdq Qb9 Qao2 QCE Qiw QT Qan Qp7 Qnl QaD Qhk Qai Qao QJ QeR QaGz Qaa Qa3 QG.
Import Qas QbC8 QayB Qa9B QPb QaGd Qa6 Qbc QaR4 Qaz Qae.
Import QbJ2 Qatz QaFS QaBX QaCn Qce Qap QBT QQ QaBJ QN Qby Qac Qab.
Import QU QaA QaCK Qbge Qbic QY QaG QaR Qar QbW Qad QaO Qgr Qh5 Qcd QaEK.
Import QbeH QaW1 Q84 QarH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:
mapped s ->w2n log+YH<=w2n tx ->Ygi s bs addr ->
YBt s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready((Ix & prior & address & lo & inner & OK & Rows) & Q)Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(conj(Yaqe s t bs pl rows n bo arr tx log builder msg fence first rv Tables(proj1 Ix)M Run)
(YdPD s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(YdPM s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv
M After Ready Rows Arg Run)).
- refine(YatI s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YcxK s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End QdFu.

Module QaY4.
Import QaBJ.
Import QcLc QaHD.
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
Import QJf QjB Qan5 Qa24 QaMY QaBW QaYO QaWS Qiw QY QT QU QaK Qap Qj9 QdN QQ Qa6 QlT Qsk Q0P Qab QXN Qaf Qao QJ Qcn Qac QaUI QavB QaBp QN Qar Qa3 Qaz Qby Qeu Qae.
Import Qcb1 QaKL Qh0 QvN Qaa Qaq Q8L QaU5 Qcb2 QbY2 QaW Qaj Qai QG.
Import Q84 QbeG.
Import QgK.
Import QdFu QaX4 QbeH QaR4 QaEK QCE Qb9 QhC QeR QaD.
Import QGw Qbdr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa4i QahW.

Import QaMo QaG.
Definition Yc6e {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):=
Yb7 x ws bs /\exists next,
YbB x ws next kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg next /\
Y4q x bs pl rows n bo arr tx log builder msg fence first kb next Gd.

Lemma Ye04 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yl y=Yl x ->
Yc6e x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->
Yc6e y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E(Placed & next & C & Loc & Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact(YnS x y ws bs E Placed)|].
exists next;refine(conj(YcD x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(YcK x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.

Theorem Yg5k input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
Y4q c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yh guestFn_get_storage_original \/body=YAo) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->
(I c ->I t) /\Yfe c t tx msg /\
(88<=w2n kb ->w2n kb+32<=w2n bs ->
(forall watch,Yafj c msg watch ->Yafj t msg watch) /\
Yc6e t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(YdD x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcK x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(YatI x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q). }
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,
reached Yz sys(Yh guestFn_record_pre_state_read)en /\Yl en=Yl c /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached Yz sys Yck before /\evaluate(Yck,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YYe _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yaey _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark & marked & before & done_ & val & AtMark & Entry & A & Write & Next & _ & Path & Read & Exit)].
- split;[exact(Frame c t E)|split;[exact(Ygl c t tx msg E)|]].
intros _ _;split;[exact(YcKs c t msg E)|]. apply(Ye04 c t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yhx c mark bs addr Entry Key)as Rk.
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(YdJr c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo & hi & Minimum & Bound & Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaN _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Ydsv input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:Y4q before bs pl rows n bo arr tx log builder msg fence first kb item(snd origin)).
{
destruct Clear as(Log & prior & address & low & inner & OK & Rows & Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(YcK marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(YdPM mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val
Mm L Rk(YcK c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows)A Write)).
}
destruct(Yk8S input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v
D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance & Records & Sep).
split.
+ intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk
(Frame c mark Entry Init)A Write).
+ split.
1:{ refine(Ygn c mark t tx msg(Ygl c mark tx msg Entry)_).
refine(Ygn mark marked t tx msg(YbDA mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write)_).
- destruct(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0.
- exact(Ygn marked before t tx msg(Ygl marked before tx msg Next)
(Ygn before done_ t tx msg Records(Ygl done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live & Gap & KB0 & hp & o & f & w & Lay & Apart).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & _).
destruct(Yepp input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
hp o f w v D Sys Path U P Work ltac:(lia)Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)
as(Through & next & Gaps & Place & Prefix).
split.
{ intros watch W.
refine(YcKs done_ t msg Exit watch(Through watch(YcKs marked before msg Next watch _))).
exact(YhTd mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
Mm Rk A Write(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
Ck watch(YcKs c mark msg Entry watch W)). }
apply(Ye04 done_ t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(YgX c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_ & _ & _ & h0 & o0 & f0 & w0 & Lay0 & _);exists h0,o0,f0,w0;exact Lay0. }
pose proof(YeNx mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge & _);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
Qed.

Theorem Yg5l input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start Yz sys ->
reached Yz sys body c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y4q c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
(body=Yh guestFn_get_storage_original \/body=YAo) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(Yg5k input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut)Init).
Qed.

Theorem Yg5i input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_storage_original)c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y4q c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(Yg5l input ctxt s0 k lower sys(Yh guestFn_get_storage_original)c t
bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear(or_introl eq_refl)).
Qed.
End QaY4.

Module QbKI.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaUw Qa5t Qa9x Qbh6 QY QU QQ Qa6 Qac QbW QaR QN Qaq Qar Qaz QHF QaO Qad Qeu Qbm Qng QaT Qcd.
Import QXX QaWS QjB QJf QaG QaA Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YbJn {F}(s t:state 64 F)bs tx msg fence first(O:word 64->N->Prop):
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first O ->
O(YE bs)64 ->YfH s tx(Build_record_table 24 52 56 32) ->
Yah bs tx ->Ya s(strlit "k")(YE bs) ->
evaluate(YdR 24 "k",s)=(None,t) ->
YZ t bs tx msg fence first O /\
(forall b len a,O b len ->YA b len a ->memory t a=memory s a) /\
(forall ws cache kb pl rows n bo arr log builder,
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer(h & q & P & Q & R)Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _ & Group & _ & Bounds).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & Slot & Width & _).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yj s tx 24=Word(Yv item))in Read.
change(Yj s tx 24=Word(Yv q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya6 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists hp,item;split;[change(Yo(Yl en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(YhL s en hp item Entry R)|]].
right;unfold key.
refine(YazE hp item(YE bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Group item In)_ _ _ _ Buffer Seg). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)Mark(YaaE _ _ _ _ Query)T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(YcD fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(YcKp en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcD s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
Mark(YaaE _ _ _ _ Query)Me T Key V Body). }
intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End QbKI.

Module QbKJ.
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
Import QdV QaA Qa6Q Qbpm QaV2 QbeA QU QqH Qqa Qp7 QaD QQ Qa6 QbKI Qayq QN Qaq Qar Qaz QaO QaxV Qeu Qng QaT.
Import Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YdD5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
YfH s tx(Build_record_table 24 52 56 32) ->
R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
set(key:=YE bs).
destruct(YbJn s t bs tx msg fence first O BsR TxR MsgR M Tables(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order K Run)as(Own & Keep & _).
destruct(Y9X(YdR 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(YcEr s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yhb7 s t _(proj1 M)Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End QbKJ.

Module QdFv.
Import QaBJ.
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
Import QdV QaA QhC Qb9 QbwB QU QaD QQ Qa6 QaEK QbKI QbKJ Qh5 QN Qaz QaO Qeu Qng.
Import Qf8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yk9p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
YfH s tx(Build_record_table 24 52 56 32) ->
YBt s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links((Ix & prior & address & lo & inner & OK & Rows) & Q)Arg Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(Yfe9 s t bs pl rows n bo arr tx log builder msg fence first(YE bs)
Tables Ix M Arg Run).
+ exists prior,address,lo,inner;split;[exact OK|].
exact(YdD5 s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner
M After Order Links Rows Arg Run).
- refine(YatI s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YbJn s t bs tx msg fence first O BsR TxR MsgR M Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order Arg Run)).
Qed.
End QdFv.

Module QdFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qamw QJf QjB Qh0 QaZ7 QctB QvN Q84 QaGd QahW Quw QaQ8 QY QT QzQ QU Qbd Qdl FirstDirectRows Qt5 QZ Qij QaD QQ Qa6 Qbc Qac QaX4 QaEK QaBJ QbKI QbKJ QdFv QN Qaq Qa3 Qaz Qby QDy QaO Qeu QaT Qav.
Import QaMo.
Import Qf8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem Yk85 {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb target in
let Clear:=fun x=>Y4q x bs pl rows n bo arr tx log builder msg fence first kb cache(snd target)in
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
I c ->Clear c ->88<=w2n ws ->Yb7 c ws bs ->
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
YfO c tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\
YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
Yb7 mid ws bs /\I mid /\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_ & old & base & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Rc0 & _) & _)).
pose proof(proj1 M)as C.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
- pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
split;[exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(Yhx z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YarJ c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(YbJn x1 mid bs tx msg fence first
(YR bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)
as(_ & Hold & Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdA c x1(w2n(YE bs))52)by exact U1.
split.
+ refine(YgX c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
* apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
* apply Buf;left;destruct Order;lia.
+ split.
* refine(Yk9p x1 mid bs pl rows n bo arr tx log builder msg fence first kb target
Mx After Order(proj1 Lx)_(YaS _ _ _)Mark).
exact(YaRH bs pl rows n bo arr tx log builder msg fence first kb target c x1
Low Room Order Gap After G1 D1 B1(or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
* destruct SepRows as(Log & prior & address & floor & items & OK & Rows & Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(YdD5 x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items
Mx After Order(proj1 Lx)
(YDo c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items
(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
Qed.
End QdFw.

Module Qa1j.
Import QaBJ.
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
Import QjB QhC Qh0 Q84 Qb9 QCE QahW Quw QU QaK Qaj QaD QQ Qa6 Qab Qai QJ Qcn QeR Qac QgK QaX4 QaY4 QaEK QdFw Qaa QN Qa3 QG Qaz Qby Qeu.
Import QaMo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yk84 input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let I:=fun x=>YBt x bs pl rows n bo arr tx log builder msg fence first kb origin in
reached QG.entry_call start Yz sys ->
reached Yz sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 c ws bs ->YsB bs tx msg item ->Yah bs tx ->
Ygi c bs addr ->Ya c(strlit "addr")addr ->
I c ->Y4q c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YfO c tx ->
evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yl y=Yl x ->I x ->I y).
{ intros x y E((Ix & prior & address & lo & inner & OK & Rows) & Q).
split.
- split;[exact(YdD x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcK x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(YatI x y bs tx msg fence first origin(Ya1 x y bs tx msg fence first E)Q). }
destruct(Yk85 c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin
Low Room Gap L Init Clear Min Placed(path_mapped _ _ _ _ Ms At)Addr Sk Order Links Cache Key Run)
as(mid & last & Visit & End & Close & A & Readable & Cm & Pm & Im & Sep).
apply(Frame last t Close).
exact(Yg5l input ctxt s0 k lower sys YAo mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v
D Sys(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))
U P Work WS B L Cm Pm Loc Order Readable A Im Sep(or_intror eq_refl)End Cut).
Qed.
End Qa1j.

Module QaY5.
Import QaBJ.
Import QcLc QaHD.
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
Import QiD QJf QjB Qh0 QvN Q84 QeD Q8L QY QT QlJ QRi QaK QaE QGB Qhk Qj9 Qeg QlT QlB Qaf Qao QJ Qcn Qac Qao3 QaUI Qaa QN Qa3 QG Qeu.
Import QgK QaGz QhC Qan5 Qan QaD QQ Qap Qae Qab.
Import Qnl Qai QaR4 QaGe.
Import QuC Qby Qaz QaBG QCE QaEK Qatd QeR Qp7 QaW QuH.
Import QaKL QGw Quw.
Open Scope N_scope.
Import QU Qa1j QahW Quw Qij.
Import QaY4 QaX4 QaMo QaBJ Qiw Qi7 Qavl QaV5 QbW Qar QaBW QaYO QdN Qa6 Qan5 Qatz.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YdWL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target(Gd:row_guard):
YBt s bs pl rows n bo arr tx log builder msg fence first kb(dispatchOrigin,target,Gd) ->
Ygi s bs target.
Proof.
intros((Reads & prior & address & lo & inner & _ & (_ & (_ & _ & _ & _ & _ & Tables & _) & _)) & _ & Key).
destruct Key as[Sep|Created].
+ assert(Q:YdQ s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp & _ & _ & _ & H & Al & _).
destruct(Ybn9 s bs target hp H Al(proj2(YfL s bs tx target Reads Q)))
as(tab & Slot & h & r & Ph & Addr & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(Ya6 s h h0 r r0(proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+ destruct(proj2(YkJ s bs tx msg fence first target Created Reads))
as(h & r & H & Slot & Row & Size & Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.

Theorem Yemd input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,sys))) ->
Yba start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YsB bs tx msg cache ->
mapped h ->YfO h tx ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 h ws bs ->w2n kb+128<=w2n ws ->
(forall u p ol ort v z,lreach opcode h Yof u ->
QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->
Y4q(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->
lreach opcode h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
body=Yfg /\
Ya(set_locals ls(dec_clock x))(strlit "addr")target /\
YfO(set_locals ls(dec_clock x))tx /\
(forall watch,(forall u ol,lreach opcode h Yof u ->
Yafj(set_locals ol(dec_clock u))msg watch) ->
Yafj(set_locals ls(dec_clock x))msg watch) /\
Yc6e(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(YLI h x site args Lex Call)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args body ls rt(YcV _ _ _ _(proj1 M)Lex)Tx Call En)as(-> & Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
destruct(YeXq h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u Yof read_args Visit Called)as(_ & _ & _ & _ & Earlier).
destruct(Yblz h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target Yof read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> & Pc & C & K & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(Yg5k input ctxt s0 k lower sys(Yh guestFn_get_storage_original)
(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Addr
(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl)Read Cut))as(OriginalRecords & Cached).
split.
- exact(proj2(Ygl z(set_locals ls(dec_clock x))tx msg E)
(proj2 OriginalRecords(proj2(Ygl u(set_locals ol(dec_clock u))tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move & After).
split;[|exact(Ye04 z(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(YcKs z _ msg E watch(Move watch(Before u ol Visit))).
Qed.
End QaY5.

Module Qa14.
Import QaBJ.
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
Import QiD QJf QjB Qh0 QvN Q84 QeD Q8L QY QT QlJ QRi QaK QaE QGB Qhk Qj9 Qeg QlT QlB Qaf Qao QJ Qcn Qac Qao3 QaUI Qaa QN Qa3 QG Qeu.
Import QgK QaGz QhC Qan5 Qan QaD QQ Qap Qae Qab.
Import Qnl Qai QaR4 QaGe.
Import QuC Qby Qaz QaBG QCE QaEK Qatd QeR Qp7 QaW QuH.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition Yd0d {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
exists prior old address lo items,Gd address items /\Ybs s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.

Definition Yd0c {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
let I:=fun x:state 64 F=>YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YJ site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.

Theorem YiwZ input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YD s ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
Yqc s ->Ycx bs tx msg fence first s ev ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(Yz,s))) ->
Ycb1 s bs pl rows n bo arr tx log builder msg fence first ->
Yd0d s bs pl rows n bo arr tx log builder msg fence first Gd ->
Yd0c s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->
Yfbx start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior & old & address & lo & items & OK & Rows)Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(YbFR input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site At E Ev Warm Core Target Head)as(_ & key & ptr & addr & Fr & Name & Key & Fit & _ & P & C & Query).
rewrite Kb in Key;injection Key as <-;rewrite Ptr in P;injection P as <-;rewrite Cell in C;injection C as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & w & _ & _ & Max & BT & TF & FM & MF & FH & Bs & Ts & _) & _) & _).
destruct Core as(bs0 & tx0 & B & T & _ & Reads).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct(YbqC input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & Gap & Before & After).
rewrite Journal in J;injection J as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yj5 input ctxt s0 k s D Site)as(block & buf & Low & _ & BL & Buf & Room).
rewrite Bs in BL;injection BL as <-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as <-.
assert(Init:YBt h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(YdD s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(YcK s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E
(YCn s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u L.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Hit.
destruct(Ylm input ctxt s0 k s q u D Site Hit)as(b & Hb & Sk).
rewrite(YDW s u _(proj1 M)Hit),Bs in Hb;injection Hb as <-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaN _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(YbPP h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args
(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All
(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready & Pass & Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(Ydpg h bs tx msg fence first target New Bad).
Qed.
End Qa14.

Module QdFx.
Import QaBJ.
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
Import QaA QhC Qb9 Qbic Qbge QaCK QY QT QU QaD QQ QaEK Qh5 QN Qar Qad Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Yk9t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:
mapped s ->w2n log+YH<=w2n tx ->
YBt s bs pl rows n bo arr tx log builder msg fence first kb origin ->
Yj s msg 160=Word(Yv r) ->YaM s hp r ->Yo s hp ->
YbA1 r hp key ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After((Ix & prior & address & lo & items & OK & Rows) & Mode)Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
split.
- split.
+ exact(Yfbk s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret
Tables Ix(or_intror Slot)M T K V Run).
+ exists prior,address,lo,items;split;[exact OK|].
exact(Ydeu s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret
M After Rows(or_intror Slot)Tr H Q T K V Run).
- refine(YatI s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd4 t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YaSE s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined
(or_intror Slot)Tr H Q T K V Run)).
Qed.
End QdFx.

Module Qa1k.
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
Import Qi7 Qavl QhC Qbdq Qb9 Qao2 QCE Qiw QT Qan Qp7 Qnl QaD Qhk Qai Qao QJ QeR QaGz Qaa Qa3 QG.
Import Qas QbC8 QayB Qa9B QPb QaGd Qa6 Qbc QaR4 Qaz Qae.
Import QbJ2 Qatz QaFS QaBX QaCn Qce Qap QBT QQ QaBJ QN Qby Qac Qab.
Import QU QaA QaCK Qbge Qbic QY QaG QaR Qar QbW Qad QaO Qgr Qh5 Qcd QaEK.
Import QjB QaJU QgW Qcj QdFx QJf QsA QdN QaKL Qt5 Qij QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yk9s {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
YBt c bs pl rows n bo arr tx log builder msg fence first kb target ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YBt t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After(Rows & Mode)Run.
destruct(proj1(YcxL c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run))
as(e & u & hp & rv & G & D & B & W & Me & Slot & Tr & H & Q & T & K & V & Body & E).
pose proof(YaRH bs pl rows n bo arr tx log builder msg fence first kb target c e
Low Fit Order Gap After G D B(or_intror(or_intror W))Rows Mode)as Pre.
destruct(Yk9t e u bs pl rows n bo arr tx log builder msg fence first kb target b hp
(YE bs) (n2w 1)rv Me After Pre Slot Tr H(or_intror Q)T K V Body)as(Ru & Qu).
refine(YaRH bs pl rows n bo arr tx log builder msg fence first kb target u t
Low Fit Order Gap After(f_equal(@globals _ _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)_ Ru Qu).
left;intros ptr _;rewrite(f_equal(@memory _ _)E:memory t=memory u);reflexivity.
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem Yg5s {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
target site args body ls rt v:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->
YBt x bs pl rows n bo arr tx log builder msg fence first kb target ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YBt z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here(Rows & Mode)En Run.
destruct(proj1(YaJN h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name & Prefix & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
refine(Yk9s e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target
Mx Fr Name(All site x Lex) (Yh5 x e fl ev c d eq_refl Car)L Order
(YcD x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low Fit Gap After _ Run).
exact(YaRH bs pl rows n bo arr tx log builder msg fence first kb target x e
Low Fit Order Gap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl))Rows Mode).
Qed.
End Qa1k.

Module Qapf.
Import QeX QjA Qar QaBp.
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
Import QiD QJf QjB Qh0 QvN Q84 QeD Q8L QY QT QlJ QRi QaK QaE QGB Qhk Qj9 Qeg QlT QlB Qaf Qao QJ Qcn Qac Qao3 QaUI Qaa QN Qa3 QG Qeu.
Import QgK QaGz QhC Qan5 Qan QaD QQ Qap Qae Qab.
Import Qnl Qai QaR4 QaGe.
Import QuC Qby Qaz QaBG QCE QaEK Qatd QeR Qp7 QaW QuH.
Import QaMo.
Import QGw QcC QaT.
Import Qa1i Qf3 QcH.
Open Scope N_scope.
Import QU Qa1j QahW Quw Qij.
Import QaY5 Qatz QaBW.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Import Qa14 Qa1k QaY4 QaX4 QaBJ Qiw.
 
Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=
fun _ items=>Ycn s bs tx msg fence first frames ->
forall p r,List.In(p,r)frames ->forall base len,Yef s p base len ->
forall q,List.In q items ->Yat(Y6Z base len)q.

Definition YaLi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
Ycb1 s bs pl rows n bo arr tx log builder msg fence first /\
exists ws item old,YaA s ws item /\
Y4q s bs pl rows n bo arr tx log builder msg fence first old item Gd.

Import QaHD.
Definition Ylnh {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=
forall h,reached Yz s opcode h ->Yl h=Yl s ->
forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
let I:=fun x:state 64 F=>YBt x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in
forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\
(f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h Yof u ->
Yafj(set_locals ol(dec_clock u))msg watch) ->
Yafj(set_locals ls(dec_clock x))msg watch).

Theorem YaLh input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YD s ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
Yqc s ->Yau s ->Ycx bs tx msg fence first s ev ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,s))) ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YaLi s bs pl rows n bo arr tx log builder msg fence first Gd ->
Ylnh s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev(child & rec & a & b & Fr & Lo & Gap & Stack & L)Core LinksAt Target U P Cut M Journal(Head & cw & item & old & Live & Log & floor & address & lo & items & OK & Rows & Apart)
h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold YD in Ev,Ch;rewrite Ev in Ch;injection Ch as <-.
pose proof(proj1 L)as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(YbqC input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg & J & _ & KeyGap & Before & After).
rewrite Journal in J;injection J as <-.
destruct(Yj5 input ctxt s0 k s D Site)as(block & key & Low & _ & BL & Key & Fit).
rewrite Bs in BL;injection BL as <-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite <-(f_equal(@globals _ _)E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as <-.
change(2701131776<=w2n kb)in Low.
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)
as(Order & ws & cache & WS & Work & PW & Loc & Placed & Cache & _).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St & Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u Visit.
pose proof(Qaa.Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Hit.
destruct(Ylm input ctxt s0 k s q u D Site Hit)as(b0 & Hb & Sk).
rewrite(YDW s u _(proj1 M)Hit),Bs in Hb;injection Hb as <-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(Yg5s h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)site args body ls rt v
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order _
(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)
KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y4q h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(YcK s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E
(YCn s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Ye3F h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All
(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0 & tx0 & B & T & Code & Read).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
assert(Ix:YdG s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm0 & target0 & Ptr0 & Cell0 & Safe & Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yj in Ptr0,Cell0;rewrite <-Mem in Ptr0,Cell0.
unfold Yj in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_ & Linked & _).
assert(HeadLinks:YfO h tx).
{ apply(proj2(Ygl s h tx msg E)).
unfold YfO;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h Yof u ->
QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->
evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->
Y4q(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YJ Yof(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u Yof read_args ol Visit Here). }
destruct(Yemd input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc
(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell
(Yhx s h bs target E Readable)ChCache(YnS s h ws bs E Placed)PW Sep Lex Call En)
as(-> & Addr & Links & Transfer & Place & fresh & Prefix & Gaps & Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
pose proof(YaRH bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))
ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(Yk84 input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws fresh v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After Prefix Place Gaps Order
(YdWL _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init)Addr Init
Clear ltac:(lia)Fit KeyGap ltac:(lia) (All site x Lex)Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(Yblz h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt
(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell
(Yhx s h bs target E Readable)ChCache(YnS s h ws bs E Placed)PW Lex Call En)
as(-> & Pc & C & K & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Call En)as Enter.
refine(Yg5i input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache v
D Site(Qaa.Yn _ _ _ _ _ _ At Enter)U P Work WS Before After C Pc Loc Order K Addr _
Required Run Cut).
exact(YaRH bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))
ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.

Theorem YdZ5 input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YD s ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
Yqc s ->Yau s ->Ycx bs tx msg fence first s ev ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
lower<=clock(snd(evaluate(Yz,s))) ->
YaLi s bs pl rows n bo arr tx log builder msg fence first Gd ->
Yfbx start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head & ws & item & old & _ & _ & prior & address & lo & items & OK & Rows & _).
refine(YiwZ input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))
_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(YaLh input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time)Pre).
Qed.
End Qapf.

Module QaGA.
Import QaBJ.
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
Import QcH Qh0 QasL Qas QY Qb9P QaOF Qp7 Qac QbW QgK QcbZ QaKM Q4w Qapf QeX QjA Qe0 QaG Qaq Qar QcX.
Open Scope N_scope.
Import ListNotations.

 
Lemma YdT3 {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall r,List.In r inner ->forall c k,YV r c k ->YS b len c k) ->
YEC x tx log b len.
Proof.
intros(prior & (count & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv) & _)Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq & _).
assert(q=r)by exact(Ya6 x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.

Lemma YgZI {F}(x:state 64 F)frames bs pl rows n bo arr tx log buf address msg fence first lo inner:
Ybs x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner ->
(forall r,List.In r inner ->Yat
(fun b len=>exists p q,List.In(p,q)frames /\Yef x p b len)r) ->
YPB x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior & (count & H) & _).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(YdT3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.

 
Theorem Yhdi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner(Gd:row_guard):
YbR s bs ws item ->sourceBase<=w2n ws ->Yb7 s ws bs ->
w2n bs<=w2n log ->
Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->
Gd address inner ->YaLi s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & Rt & _ & Ext & _) & _).
pose proof(YeXu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Cap & BT & TF & FM & MF & FH & _).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(Yh4 s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- pose proof(Ykw s bs ws item Low W)as Fit.
split.
+ intros b len Seg;right;exact(N.le_trans _ _ _(proj2(proj2(Fit b len(or_intror Seg))))Gap).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group & _).
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r c k
Group(in_or_app _ _ _(or_introl I))S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.

Lemma YeGi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:
YbR s bs ws item ->sourceBase<=w2n ws ->Yb7 s ws bs ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first frames ->
Ykh s bs pl rows n bo arr tx log builder msg fence first /\YdEy s frames.
Proof.
intros W Low Place Rt(owns & _ & Above).
split;[exact(YeXu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(Ykw s bs ws item Low W)as Fit.
destruct Rt as(hp0 & os & fs & ws0 & _ & _ & _ & BT & TF & FM & _).
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
intros hp w q C.
destruct(cache_transfer(Yl s)s hp w q eq_refl eq_refl eq_refl C)as(K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(Ya6 s hp bs q item
(conj B'(conj V'(conj Str'(YJM _ _ _ _ _ _ T'))))
(conj B(conj V(conj Str(YJM _ _ _ _ _ _ T))))_).
change(Yj s ws 32=panSem.Word(Yv q))in Sl';congruence. }
subst q;intros b len c k(p & r & I & Rel)Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End QaGA.

Module QdFy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaLZ QaBp QcX Qadg Q8L QaI Qaq Qar.
Open Scope N_scope.

Lemma YhSL {F}(s:state 64 F)msg hp ws item:
YbR s hp ws item ->w2n ws<=w2n msg ->
Yat(Yb8f msg)item ->Yc4x s msg.
Proof.
intros(W & (_ & Slot) & _ & _ & R)Low Apart top w i(W1 & (_ & Slot1) & _ & _ & R1).
rewrite W in W1;injection W1 as <-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite <-(YaJI s top i R1),<-Addr,(YaJI s hp item R).
exact(conj Low Apart).
Qed.
End QdFy.

Module QaAs.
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
Import QJf QlJ QvU QaK QdN Qac QJ QaLZ QdFy QgK QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem YaDx input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
YZJ start s ev rec /\Yc4x(Yl s)msg.
Proof.
intros D start Site Links Owner.
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Kb & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)
as(_ & ws & item & WS & Work & _ & Loc & _ & Prefix & Apart).
pose proof(YcD s(Yl s)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold QR6.Yd2 in Kb;rewrite Kb in Eq;injection Eq as <-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp & _ & _ & _ & _ & Cache) & _).
pose proof(proj1 Links)as(_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
apply(YhSL(Yl s)msg hp ws item Cache ltac:(lia)).
intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End QaAs.

Module QaSH.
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
Import Parameters.

Import QuN QaEH QaYN Qxu QLx QVS QY QT QU Qjf Qfq QeJ Qga QaK QZ Qap QaE QbQ QaV Qbr Q19 Qaco Qab4 QQ QbS Qbp Qa1T QJ Qbv Qac Qag QaS QiU Qaa QN QG QgS Qet Qaw.
Import QcK QbA Qsb Qj9 QBE Qatc Qb8 BBCopy.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate dispatcher.

Theorem YdDP {F}(start a out:state 64 F)ev rec l op:
mapped start ->reached QG.entry_call start Yz a ->
160<=op<=164 ->eval a Yan=Some(ValWord(n2w op)) ->mapped a ->YG ev ->w2n rec+104<=w2n ev ->
Yaw a ev rec ->YK4(Yl a)ev rec l ->Yab a ev ->Y7 a ->YdU a ->evaluate(Yz,a)=(None,out) ->
qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Yub a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32 & G64 & Gas & Align & _).
assert(Al:Ydp a ev)by(eexists;exact(conj H32 Align)).
set(gas:=Y8(memory a)ev 64)in *.
set(height:=Y8(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybo.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(intros;apply(YgC a x y ev rec);assumption).
set(en_d:=YaY a(n2w op)).
pose proof(Yis _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YbgV en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yei a en ev rec MG St)as Sen.
assert(W:YK4 en ev rec l)by(change(YK4(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:Yab en ev)by exact(Yej a en ev MG Bf).
assert(Baen:Y7 en)by(unfold Y7,YaL in *;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in *;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y1p en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Ymo a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YeGQ start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaU o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz & _) & Bz & _ & Oz & _).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(Y3o a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(YaiS a out ev rec _ Fetch M Fe Gap(conj(proj1 St)Bf)_ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz & _) & Bz);exact(conj(proj1 Sz)Bz).
Qed.
End QaSH.
