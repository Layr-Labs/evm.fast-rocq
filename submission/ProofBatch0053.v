From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0021 ProofBatch0012 ProofBatch0018 ProofBatch0023 ProofBatch0032 ProofBatch0034 ProofBatch0004 ProofBatch0003 ProofBatch0013 ProofBatch0029 ProofBatch0005 ProofBatch0002 ProofBatch0025 ProofBatch0014 ProofBatch0001 ProofBatch0052 ProofBatch0036 ProofBatch0035 ProofBatch0009 ProofBatch0051 ProofBatch0039 ProofBatch0024 ProofBatch0047 ProofBatch0049 ProofBatch0038 ProofBatch0040 ProofBatch0046 ProofBatch0037 ProofBatch0011 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0026 ProofBatch0010 ProofBatch0020 ProofBatch0044 ProofBatch0041 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0045 ProofBatch0017 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.string Require string.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QaYA.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QaX QG QN QaN QxR.
Import lemmas.
Import QaVn Qag QeI Qav.
Definition Ycsy(e:exp 64):option N:=match e with|Op asm.Add[Var Global g;panLang.Const w]=>if decide(g=Yiu)then Some(w2n w)else None|_=>None end.
Lemma Ycsz {F}(s:state 64 F)ws e off w:FLOOKUP(globals s)Yiu=Some(ValWord ws) ->Ycsy e=Some off ->eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold Ycsy in K;destruct e;try discriminate K;destruct b;try discriminate K;destruct l as[|a[|c[|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as<-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as<-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition Yct0(key:mlstring)cap(name:mlstring)e:=if decide(key=name)then match Ycsy e with Some off=>off<=?cap|None=>false end else true.
Lemma Yct1 {F}(s:state 64 F)ws key cap e w:FLOOKUP(globals s)Yiu=Some(ValWord ws) ->Yct0 key cap key e=true ->eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold Yct0 in K;destruct(decide(key=key));[|contradiction].
destruct(Ycsy e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(Ycsz s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with|Seq a b|If _ a b=>pointer_stays_bounded key cap a&&pointer_stays_bounded key cap b|While _ b=>pointer_stays_bounded key cap b|Dec name _ e b=>Yct0 key cap name e&&pointer_stays_bounded key cap b|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&Yckc f&&pointer_stays_bounded key cap b|panLang.Call(Some(None,None))f _=>Yckc f|panLang.Call _ _ _=>false|_=>framed key p end.
Lemma Yct2 key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition Yct3 {F}(s:state 64 F)key cap:=forall w,Ya s key w ->w2n w<=cap.
Lemma Yct4 {F} p(s t:state 64 F)r key cap bound:pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->Yct3 s key bound ->Yct3 t key bound.
Proof. intros P E Good B w H;apply B;unfold Ya in*;rewrite<-(Ybg key p(Yct2 key cap p P)s t r E Good);exact H. Qed.
Lemma Yct5 {F}(start:state 64 F)root ws key cap:code start=Yi ->FLOOKUP(globals start)Yiu=Some(ValWord ws) ->keeps_key Yiu YNl root=true ->pointer_stays_bounded key cap root=true ->Yct3 start key(w2n ws+cap) ->forall a e u,reached root start(panLang.Store a e)u ->Yct3 u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true/\Yct3 s key(w2n ws+cap)) \/excludes_site Yckb Yckc p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(YN _ _ C _ _ At)as Cs.
destruct IH as[(P&B)|Ex];[|right;exact(Yy5 _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)Yiu=Some(ValWord ws))by(rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(Yct1 s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply Yct4;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:Yckc f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(YeI _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>exact(YeI _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply Yct4;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_&B)|Ex];[exact B|discriminate Ex].
Qed.
End QaYA.
Module QaYB.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaM QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QGy QaX QN QcT Qav.
Definition Yct6(p:prog 64):=match p with|Dec i One _(Dec j One _(Seq(If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One(panLang.Load One(Var Local v)) (Dec k One _ _))_) (Dec un One _(Dec vn One _ _))))=>bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition Yct7 f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:Yct6(Yh guestFn_divmnu)=true/\ forallb(Yrq Yct6 Yct7)(functions guestAst)=true/\ forallb(YaD(Yiw Yct6(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem Yct8 {F}(s en:state 64 F):code s=Yi ->reached scan_body s(Yh guestFn_divmnu)en ->forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark&Decls&Parents).
destruct(Ygm Yct6(fun _=>false)Yct7 Decls Parents scan_body s en(Yh guestFn_divmnu)C eq_refl eq_refl R Mark)as(p&u&At&_& [Bad|(f&args&ls&rt&Filt&_& (vs&A&Look&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a[|b[|c[|d[|e[|f rest]]]]]];destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End QaYB.
Module QaYC.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QQ QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QGy QaX QN Qaa QxR QaY3 QaY4 QaY9 QaYA QaYB QeI Qag Qa9w Qa9x.
Import lemmas.
Theorem Yct9 {F}(s:state 64 F)ws addr:mapped s ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n addr ->YcsV QGy.scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=Yh guestFn_divmnu)in*.
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Stable:keeps_key Yiu YNl div=true)by reflexivity.
assert(We:FLOOKUP(globals en)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ workspace_table_checked QGy.scan_body s div en(proj1 M)eq_refl At));exact W. }
pose proof(Yct8 s en(proj1 M)At)as Fresh.
assert(Free:forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->forall cap,Yct3 en key cap).
{ intros key In bound w H;unfold Ya in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->forall a e u,reached div en(panLang.Store a e)u ->Yct3 u key(w2n ws+off)).
{ intros key off Choices;apply(Yct5 en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+intros w H;unfold Ya in Q,H;rewrite Q in H;injection H as<-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+intros w H;unfold Ya in R,H;rewrite R in H;injection H as<-;rewrite Yq by(pose proof(w2n_lt addr);lia);lia.
+apply Free;simpl;auto.
+apply Free;simpl;auto. }
destruct(Ycsx(F:=F)m n Length Cap)as(I&J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en(panLang.Store a e)u ->YcsX k m n 0 16 u).
{ intros k K;assert(S:YcsX k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto)16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(YbRj en out(w2n ws)addr(Some(panSem.Return ret))C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _(or_introl eq_refl)_ _ _ Site)as(_&Mu&Nu&Ui).
unfold YbRX,YbRV in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as<-;exact(Ptrs _ _(or_introl(conj eq_refl eq_refl))_ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as<-;unfold Ya in H,Nu;rewrite Nu in H;injection H as<-;cbn[YbRW fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as<-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as<-;exact(proj2(proj2(proj2(proj2(Idx _(or_intror eq_refl)_ _ _ Site)))_ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as<-;unfold Ya in H,Mu;rewrite Mu in H;injection H as<-;cbn[YbRW fst snd];lia|discriminate Bound].
Qed.
End QaYC.
Module QaYD.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QbX QY QGy QL3 QaX QN Qaa QxR Qa1 QK9 QaY3.
Theorem YctA {F}(s t:state 64 F)ws u m addr ret:mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YSL s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->YcsV scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm(j&limb&J&Read&Nz)Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(q&z&Q&T1& ->).
change(eval s(Ycru 216)=Some q)in Q;rewrite(Ycrv s ws 216 W)in Q;injection Q as<-.
destruct(returned_decl _ _ _ _ _ _ _ T1)as(r&z2&Rr&T2& ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Ycru 352)=Some r)in Rr;rewrite(Ycrv st ws 352 W)in Rr end;injection Rr as<-.
destruct(returned_decl _ _ _ _ _ _ _ T2)as(v&z3&Pv&T3& ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Ycru 560)=Some v)in Pv;rewrite(Ycrv st ws 560 W)in Pv end;injection Pv as<-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Reach:reached scan_body s Ycrt h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(Ycrv s ws 216 W)|reflexivity]]|apply dec_run;[exact(Ycrv _ ws 352 W)|reflexivity]]|apply dec_run;[exact(Ycrv _ ws 560 W)|reflexivity]]. }
assert(Slots:Ya h(strlit "q")(ws+n2w 216)%w/\Ya h(strlit "r")(ws+n2w 352)%w/\Ya h(strlit "v")(ws+n2w 560)%w/\Ya h(strlit "u")u/\Ya h(strlit "m")m/\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d"))by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh&Rh&Vh&Uh&Mh&D).
assert(Nh:YSL h(strlit "d"))by(exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr)as Fit.
eapply(YcsW h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite Yq by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End QaYD.
Module QNS.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaM QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QGy QL3 QaX QG QN.
Import QeI QMh.
Definition YctB(numerator:bool):=strlit(if numerator then "u" else "v").
Definition YctC(numerator:bool):=strlit(if numerator then "a" else "d").
Definition YctD(numerator:bool):N:=if numerator then 424 else 560.
Definition YctE(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(YctB numerator);Var Local(YctC numerator)].
Definition YctF num(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=YctB num/\x=YctC num) |_=>false end.
Definition YctG(num:bool):=if num then YcsE else Yb05.
Definition YctH num:=Dec(YctB num)One(Ycru(YctD num))(Seq(YctE num)(YctG num)).
Example pack_buffer_route num:unique_route[declaration_tail;seq_first](YctF num)(YctH num)(YctE num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem YctI {F}num(start s:state 64 F)ws:code start=Yi ->reached QG.entry_call start(YctE num)s ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->Ya s(YctB num)(ws+n2w(YctD num))%w.
Proof.
intros C Site W;destruct(YeX _ _ _ _ _ _(pack_buffer_route num)C Site)as(p&At&b&t& [= <-] &Edge&q&u& [= <-] &Step&_& ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(Ycru(YctD num))=Some v)in A;assert(G:FLOOKUP(globals st)Yiu=Some(ValWord ws))by exact W;rewrite(Ycrv st ws _ G)in A;injection A as<- end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End QNS.
Module QNC.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QT QaM QaB QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QbX QY QGy QaX QG QN QMh QcT Qav QNS QaB QaW Qaq.
Definition YctJ f:=existsb(fun x=>bool_decide(f=strlit x)) ["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition YctK p:=YctF true p||YctF false p.
Definition YctL(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>if decide(f=strlit "digits_divmod")then negb(YcsF p)else if decide(f=strlit "u256_to_digits")then negb(YctK p)else false|_=>false end.
Example validation_digit_sites:forallb(YaD YctL YctJ)(functions guestAst)=true/\ excludes_site YctL YctJ YyA=true/\ Ye1 YctK QG.entry_call=[YctE false;YctE true] /\ Ye1 YcsF QG.entry_call=[YcsE].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YctM(p:prog 64):=match p with|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0(Var Local a);panLang.Const w]))_=>bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition YctN(p:prog 64):=match p with|Dec q One(Op asm.Add[Var Global g;panLang.Const w]) (Dec r One _(Dec v One _ _))=>bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216/\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition Y9U(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition YctO(pack:bool):=if pack then Yh guestFn_u256_to_digits else QGy.scan_body.
Definition YctP(pack:bool):=if pack then YctM else YctN.
Example digits_body_origin pack:let mark:=YctP pack in mark(YctO pack)=true/\mark YyA=false/\ forallb(Yrq mark(fun f=>bool_decide(f=Y9U pack)))(functions guestAst)=true/\ forallb(YaD(Yiw mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw mark(fun _=>false))(fun _=>true)YyA=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem YctQ {F}pack(start en s:state 64 F):code start=Yi ->reached QG.entry_call start YyA en ->reached YyA en(YctO pack)s ->exists p u args ls rt,reached QG.entry_call start p u/\reached YyA en p u/\ (if pack then p=YctE false \/p=YctE true else p=YcsE) /\ YJ p(Y9U pack)args/\QJ.entry_call u(Y9U pack)args(YctO pack)ls rt/\ s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark&Off&Decls&Parents&No);pose proof(YN _ _ C _ _ Root)as Ce.
destruct(Ygm(YctP pack)(fun _=>false)(fun f=>bool_decide(f=Y9U pack))Decls Parents _ en s _ Ce No Off R Mark)as(p&u&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed&Safe&Packs&Wrappers).
pose proof(YaR _ _ Closed YyA en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:YctK p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YctL ?site=false=>change(negb(YctK site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc7 YctK _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:YcsF p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YctL ?site=false=>change(negb(YcsF site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(Yc7 YcsF _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End QNC.
Module QNT.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QQ QT QaM QaY QU QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QGy QEw QK9 QaX QG QN QMh Qac QbX Qaa QaYC QaYD QeI QNS Qs5.
Lemma YctR {F}num(start call mid:state 64 F)ls rt ws addr ret:mapped start ->reached QG.entry_call start(YctE num)call ->QJ.entry_call call(strlit "u256_to_digits")[Var Local(YctB num);Var Local(YctC num)](Yh guestFn_u256_to_digits)ls rt ->FLOOKUP(globals call)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n addr ->evaluate(Yh guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->memory mid addr=memory call addr.
Proof.
intros M Site(vs&Args&L&_)W Fit Run;pose proof(YctI num start call ws(proj1 M)Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(YctC num))as[v|]eqn:V;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(YN _ _(proj1 M)_ _ Site)in L;destruct(Ycrk _ _ _ _ Fn _ _ _ _ L)as(_& ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(P:Ya entry(strlit "p")(ws+n2w(YctD num))%w)by reflexivity.
apply(Yaeb _ _ _ digit_offsets entry mid _ addr(Some(panSem.Return ret))P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:YctD num<=560)by(destruct num;cbn[YctD];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(rewrite ?Yq by lia;lia);lia.
Qed.
Lemma YctS {F}(start call mid:state 64 F)ls rt ws addr ret:mapped start ->reached QG.entry_call start YcsE call ->QJ.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"]QGy.scan_body ls rt ->FLOOKUP(globals call)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n addr ->evaluate(QGy.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->memory mid addr=memory call addr.
Proof.
intros M Site(vs&Args&Lookup&_)Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(YcsG start call(proj1 M)Site)as(j&limb&J&Read&Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QGy.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_&&_)%bool eqn:Sh;[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(YfI inp(eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(D:YSL en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(YctA en mid ws u(n2w 8)addr ret Mc Ws eq_refl eq_refl D(N.le_refl _)Room(Yct9 en ws addr Mc Ws Room)Run).
Qed.
End QNT.
Module QaYE.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QQ QT QaM QaB QaQ Qbe.
Local Opaque evaluate Yi.
Import QxR QGy QaX QG QN QbX QeI QNS QNC QNT Qjn.
Lemma YctT {F}(start en:state 64 F)ws:mapped start ->reached QG.entry_call start YyA en ->FLOOKUP(globals en)Yiu=Some(ValWord ws) ->YcrR en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached YyA en p call ->FLOOKUP(globals call)Yiu=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(Yaf _ _ workspace_table_checked YyA en p call(YN _ _(proj1 M)_ _ Root)eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(YctQ true start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
assert(S:exists num,p=YctE num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_<-];exact(YctR num start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
- assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(QGy.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(YctQ false start en u(proj1 M)Root Reach)as(p&call&args&ps&rt&Full&At&Sites&Here&E& ->).
subst p;destruct Here as[_<-];exact(YctS start call v ps rt ws a rv M Full E(Keep _ _ At)Above Run).
Qed.
End QaYE.
Module Qjw.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgW QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN QhI QaB QaXw QaYE.
Theorem YctU input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hdr,reached QG.entry_call start Ypi out/\reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaJ(w2n hdr)(globals out) /\YcO out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcrX input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&out&hdr&ws&Root&W&Visit&Next&Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(YctT start en ws M Root W))]].
Qed.
End Qjw.
Module Qi7.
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
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QaX Qar QiW Qiz Qcc Qai QCl Quj.
Theorem YctV:Ycqp Ycpr Ypi YAn.
Proof. unfold Ycpr;repeat first[apply Ycqs|apply Ycqq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition YctW(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f[panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem YctX {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ypi s ->lower<=clock s ->YZ s.
Proof. intros M B Prior Saved At Cut;eapply(Yld YctW start s Ypi lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qi7.
Module QjD.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbw QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdf QcN Qac QhI QaI QaB Qjw Qi7 Qiz QiC Qbl QcA QeT Qbw QgP Qag Qc6.
Theorem YctY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr,reached QG.entry_call start YAn t/\reached YAn t(Yh guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals t) /\YcO t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctU input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Site&Next& (floor&Ptr&Low&High) &Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctX start s lower M(Yaa _ _ _ D)Prior Saved Site ltac:(pose proof(Yas _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctV _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&_);destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
apply(YqT s t hdr hdr Table(N.le_refl _)).
- rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 QgP.block_pointer_after_init) (before_mark(Ylo "execute_block")Ypi,s)(proj1 Ms)eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycpl s last hp fp sp Ms P O Run);lia.
Qed.
End QjD.
Module QaYF.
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
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QgM.
Import QiF QaEj Qnj QaQ QaDd QaDf QaS Qc6 Qo8.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition YPt k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition YctZ:=YrI YbdS(strlit "lst_new").
Lemma Ycta {F} low:@YtF(YaJ low)F YctZ.
Proof. exact(@YE3 _(Yts low)F YbdS(strlit "lst_new") (YbdT low)). Qed.
Lemma Yctb {F}k(s t:state 64 F)args pc ls sh ret low frame:mapped s ->QJ.entry_call s(YPt k)args pc ls sh ->YaJ low(globals s) -> (forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaJ low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs&Args&L&Tick);rewrite(proj1 M)in L.
split.
- apply(Ycta low(YPt k)ltac:(destruct k;vm_compute;reflexivity)vs pc ls sh L(dec_clock s)t ret M Floor Run).
- destruct Floor as(hp&Heap&Lo&Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+rewrite(Ybnw _ _ _ _(dec_clock s)t ret L(proj1 M)Run);exact Held.
+destruct(Ybju ListHeader s args pc ls sh(proj1 M)Call)as(-> &cap&Cap).
exact(YbjW(set_locals ls(dec_clock s))t hp cap ret frame(proj1 M)Heap Hi Cap Run Below Held).
+destruct(Ybju HashTableHeader s args pc ls sh(proj1 M)Call)as(-> &key&cap&Key&Cap).
exact(Ybjk(set_locals ls(dec_clock s))t hp key cap ret frame(proj1 M)Heap Hi Key Cap Run Below Held).
Qed.
End QaYF.
Module QhY.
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
Import QaM QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Q7j QWx Qa7 QaO QgI Qf0 QtU QbX QdV QgM.
Import QiF.
Import QaYF QcN QaQ QaS ProtectedGlobal Qa4.
Definition Yctc(low:N) (m:YxU):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low;holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition YK3 {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaJ(w2n bo+88)(globals s) /\YcO s hdr.
Lemma Yctd {F}k(s t:state 64 F)args pc ls sh ret:code s=Yi ->QJ.entry_call s(YPt k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C(vs&_&L&_)Run key K;rewrite C in L.
refine(YbM key 4(YPt k)_ vs pc ls sh L(set_locals ls(dec_clock s))t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma Ycte {F} k(s t:state 64 F)args pc ls sh ret hdr bo:mapped s ->YK3 s hdr bo ->QJ.entry_call s(YPt k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YK3 t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Call Run.
destruct(Yctb k s t args pc ls sh ret(w2n bo+88) (Yctc(w2n bo+88)(memory s))M Call Floor ltac:(auto)ltac:(intros a A;reflexivity)Run)as(Ft&Mem).
pose proof(Yctd k s t args pc ls sh ret(proj1 M)Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(YqT s t hdr hdr Tab(N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma Yctf {F}(s t:state 64 F)hdr bo off value:mapped s ->YK3 s hdr bo ->off<88 ->evaluate(Store(YfP(strlit "bo")off)value,s)=(None,t) ->YK3 t hdr bo.
Proof.
intros M(Bo&Low&Floor&Tab)Off Run;destruct Floor as(hp&H&End&Cap).
pose proof(proj2(Ybr _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold YaJ;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(YqT s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(YtE s t(YfP(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdQ _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End QhY.
Module Qi5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY QgW QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbs.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QaX QaYF QhY Qb9 QiW.
Definition YwC:=YavE "bal_init" Ytm.
Definition Yctg(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->YK3 s hdr bo ->reached p s sysbody sys ->exists t,reached p s YwC t/\reached YwC t sysbody sys/\YK3 t hdr bo.
Lemma Ycth:Yctg YwC.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma Ycti off value q:off<88 ->Yctg q ->Yctg(Seq(Store(YfP(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system) (Store(YfP(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo(YI _ _ _ _ E M)(Yctf _ _ _ _ _ _ M Layout Small E)Tail)as(t&At&Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma Yctj k key sh args q:YY7(YPt k)=true ->Yctg q ->Yctg(DecCall key sh(YPt k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&st&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(YfE _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(Ycte k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YI _ _ _ _ E M)as Map;lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t&At&Rest)end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem Yctk:Yctg Ytm.
Proof. repeat first[apply Ycth|apply Ycti;[vm_compute;reflexivity|]|apply(Yctj BlockAllocate);[reflexivity|]|apply(Yctj BlockList);[reflexivity|]]. Qed.
End Qi5.
Module QaYG.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QgW QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qbs Qak QhI QaB QjD QbY QeV.
Theorem Yctl input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hdr,reached QG.entry_call start Yjs en/\reached Yjs en(Yh guestFn_process_unchecked_system_transaction)sys/\YaJ(w2n hdr)(globals en) /\YcO en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YctY input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&Visit&Next&T).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YpB YavI)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(YaR _ _(proj1 header_excludes_system)YavI _ _ sys(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QaYG.
Module QaYH.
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
Import QaA QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qb9 QaXW QUi QaRi Qar QcB.
Theorem Yctm {F}(s a t:state 64 F)hdr hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n hdr<=w2n hp ->YcO s hdr ->evaluate(Yup,s)=(None,a) ->evaluate(Yq9,a)=(None,t) ->let next:=Yac hp(n2w 88)in FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next/\YaH t next fp sp/\YbD next fp sp/\YcO t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B&Pa&Oa&Room).
pose proof(YI _ _ _ _ Alloc M)as Ma.
destruct(Ytu s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_&_&_&G).
pose proof(Ycc3 s a(strlit "bo")88(proj1 M)Alloc)as Mem.
destruct(YbP _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&rt&rv&mid&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y9D a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac hp(n2w 88)));lia)Body)as(Globals&Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold YaH;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(YqT s(set_locals(locals a)mid)hdr hdr T(N.le_refl _)).
+change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+rewrite(proj2(YI _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End QaYH.
Module QjW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QcN Qbs Qac QhI QaI Qar QbY QeV QaYG QaYH Qb9 Qcc Qai QCl Quj.
Theorem Yctn input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start Ytm t/\reached Ytm t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbD hp fp sp/\YcO t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yctl input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yaq s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[exact(Yaa _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Yup,_)=(None,_),B:evaluate(Yq9,_)=(None,_) |- _=>destruct(Yctm _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End QjW.
Module QaYI.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QrA Qth QAp QzI Qnl Qcq.
Import Qy7 Qdq QaT QeZ Qde.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=match plan with|[]=>w2n lo<=w2n hi|f::more=>w2n lo<=w2n(field_start f) /\YCS s base(field_start f)(field_limit f)(field_spec f) /\ w2n(field_limit f)<=w2n hi/\allocated_fields s base(field_limit f)hi more end.
End QaYI.
Module QaYJ.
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
Import QaB Qbm QT Qax QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ycto:prog 64:=Seq(YboY "bal_key_buf"(panLang.Const(n2w 64))) (Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yctp {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Ycto,s)=(Some(panSem.Return ret),t) ->let stop:=Yac hp(n2w 64)in Yn t stop/\w2n hp+64<=w2n stop<=w2n Yy/\ aligned 3 stop/\memory t=memory s/\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold Ycto in Run;destruct(YaG(YboY "bal_key_buf" _)_ s t ret eq_refl Run)as(u&A&Tail).
destruct(YaG(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z&Assign&End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold YboY in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yd8 en fin(n2w 64)v C eq_refl Body)as(h&Hp&Room&Bound& -> &Mem&Gl).
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(HP:Yn fin(Yac hp(n2w 64)))by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yac;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin|+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaYJ.
Module QaYK.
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
Import QN QT QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qde.
Import QaYI QaT QeZ Qa0 Qcq Qnl.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Definition Yctq name size half:prog 64:=Call(Some(Some(Global,name),None))(strlit "htab_new")(YI6 size half).
Lemma Yctr {F}(s t:state 64 F)name hp size stride half:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->name<>strlit "heap_ptr" ->YboD size stride half=true ->evaluate(Yctq name size half,s)=(None,t) ->FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,Yzs t hp stop size stride) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold Yctq in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YI6 extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as<-.
destruct(Y6v en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> &stop&Ptr&A&Bounds&Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+unfold Yn;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+split;[exact A|split;[exact Bounds|]].
eapply YbnY;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(YbkA en fin hp _ a M H Lim B Body).
Qed.
End QaYK.
Module QfS.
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
Import QN QT QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qde.
Import QaYI QaT QeZ Qa0 Qcq Qnl.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbm QaB QaYJ QaYK Qag Qfn.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint YsV(rows:list builder_table):prog 64:=match rows with[]=>Ycto|r::rs=>Seq(Yctq(builder_name r)(builder_size r)32)(YsV rs)end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].
Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>negb(bool_decide(builder_name r=strlit "heap_ptr")) &&YboD(builder_size r)(builder_stride r)32&&forallb(entry_ok(builder_name r)YVF)(functions guestAst) &&keeps_key(builder_name r)YVF(YsV rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\ w2n lo+88<=w2n stop/\YBI s stop lo(builder_size r)(builder_stride r)YBT/\ initialized_builder_tables s stop buf rs end.
Theorem Ycts {F} rows(s t:state 64 F)hp ret:check_builder_rows rows=true ->mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(YsV rows,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(Yctp s t hp ret(proj1 M)H Lim Run)as(P&End&A&Mem&Buf).
exists hp,(Yac hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] &More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaG(Yctq(builder_name row)(builder_size row)32)(YsV rs)s t ret eq_refl Run)as(u&E&Tail).
destruct(Yctr s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G& (hi&Ptr&A&Room&Created) &Old).
destruct(IH u hi More(YI _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf&stop&Stop&Align&Heap&BufAl&End&Buf&Layout&Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+exists hi;split;[rewrite(Yao _ _ Closed(YsV rs,u) (proj1(YI _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(YbnY u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem Yctt {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->evaluate(Yh guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->exists buf stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n stop<=w2n Yy/\ FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(Ycts builder_rows s t hp ret builder_rows_checked). Qed.
End QfS.
Module Qb8.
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
Import QaA Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QaX Qfn QhY Qi5 QfS Qi7 QbY Qar Qcc Qai QCl Quj.
Definition YaM:=YavE "process_unchecked_system_transaction" YwC.
Definition YPr:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:YwC=Seq YPr(Seq panLang.Skip YaM).
Proof. reflexivity. Qed.
Lemma Yctu {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YwC s ->lower<=clock s ->YZ s.
Proof. intros M B Prior Saved At Cut;eapply(Yld(Ylo "bal_init")start s YwC lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma Yctv {F}(s t:state 64 F)hdr bo:mapped s ->YZ s ->YK3 s hdr bo ->evaluate(YPr,s)=(None,t) ->YK3 t hdr bo.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yctt en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yao _ YVF _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(YqT s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb8.
Module QjH.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA QQ QgW QbN QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QcN Qbs Qac QhI QaI QaA Qar QbY QeV QaYG QaYH Qb9 Qcc Qai QCl Quj QUi QdS Qa5l QHE Qaa Qad QaXW QaL.
Import alignment.
Lemma Yctw {F} (s t:state 64 F)bo:code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->evaluate(Yq9,s)=(None,t) ->Yl t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
destruct(Y9D s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G&_).
unfold lookup_code in Look;rewrite C,Y0m in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YavA 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.
Theorem Yctx input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr bo hp fp sp,reached QG.entry_call start Ytm t/\reached Ytm t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbD hp fp sp/\YcO t hdr/\Yan t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(Yctl input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yaq s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[exact(Yaa _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Yup,_)=(None,_),B:evaluate(Yq9,_)=(None,_) |- _=>destruct(Yctm _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yac bo(n2w 88)));lia).
assert(Z:Yl t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(Yup,s)=(None,?allocated),Clear:evaluate(Yq9,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(Yctw allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7L;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End QjH.
Module QaYL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qab QaM QJ QN QeO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QDE.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(Yoe opt).
Example account_heap_checked:YbWL(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi YbWL.
End QaYL.
Module Q4E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qkk Qnl QNn.
Lemma Ycty {F}(s t:state 64 F)base bs tab:YG1 s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YG1 t base bs tab.
Proof.
intros(Bs&Slot&B&Gap&TEnd&Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Same;[exact(proj2 Slot)|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks&ns&ord&half&pos&next&Ready&Count&Twice&Min&Ak&An&Ao&End)].
+left;apply(YQC s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yl;rewrite Same;[reflexivity|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia].
+right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Ybmg s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YlI;lia)Dom Byte).
intros seg len a Member(Low&High).
pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
destruct Member as[(-> &_)|[(-> &_)|[(-> &_)|(-> &_)]]];lia.
Qed.
End Q4E.
Module Q3H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcq QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QNn Qnl.
Lemma Yctz {F}(s:state 64 F)hp next bs tab:YG1 s hp bs tab ->w2n hp<=w2n next ->YG1 s next bs tab.
Proof.
intros(B&Slot&Low&Gap&Fit& [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(YbnY s s hp next tab 20 24 YBT Empty H eq_refl);auto.
- right;destruct Live as(ks&ns&ord&half&pos&n&Ready&Lim&Count&Min&Ak&An&Ao&Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q3H.
Module QaYM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QDE Qda QbC QaB QaS Qag Qu2 QNn Q4E QgP Qc6.
Theorem Ycu0 {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp limit bs tab,Yn z hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YG1 z limit bs tab ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YG1 t limit bs tab.
Proof.
intros Map Run;rewrite YxI in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaG(If YrW Yg7 panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(YrC _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yqo _(Yts(w2n hp))_(YbWM(w2n hp))Yg7 eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YG1 u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
apply(Ycty b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(YcbN b u hp M Hp Hi Call);lia].
exact(Yao _ _(proj1 QgP.block_pointer_after_init) (Yg7,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End QaYM.
Module QaYN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QDE Qda QbC QaB QaS Qag Qu2 Qc6 Qy0.
Theorem Ycu1 {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall hp,Yn z hp ->w2n hp<=w2n Yy ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z/\be t=be z/\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite YxI in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaG(If YrW Yg7 panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(YrC _ _ _ _ Test)as[(flag&_&_&Call)| ->].
- assert(M:mapped b)by exact(YI _ _ _ _ Get Map).
destruct(Yqo _(Yts(w2n hp))_(YbWM(w2n hp))Yg7 eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop&H&Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Yao _ _(proj1 message_transaction_pointer) (Yg7,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(YcbN b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End QaYN.
Module QFe.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN QeO QaB Qq9 QkI QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import asm.
Import QaRW QfM Qic Qad QDE QaS Qae.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(Yoe opt).
Import QaYL QaYM QNn.
Local Opaque guestAst Yi YbWL.
Import QaYN.
Lemma Ycu2 {F} root(start ex ef:state 64 F)target ev:reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target/\Yj mark=Yj ex/\ evaluate(Yep 8 "addr",mark)=(None,after) /\reached root start opttail after/\ evaluate(opttail,after)=(Some(panSem.Return val),result) /\ reached root start codebody lookup/\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\ Ya lookup(strlit "addr")target/\Yj ef=Yj codefin/\ (forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YG1 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YG1 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yt6 result owner tab stop ->Yt6 lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&acc&endget&endext&A&L&GetAt&Get&Post&Tail&ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in*end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YMU _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args&pc&ls&rt&v&z&last&Args&Lk&OptAt&Body&_).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in*end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Body)as(after&Mark&OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YMU _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual&f&locs&sh&cv&fin&lastc&Ar&Look&CodeAt&Code&TailAt&TailEnd&TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as<-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Ykz _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YbWM low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(Ycu0 get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(Ycu1 get endget acc M Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(YcbS get endget hp acc M H Fit Get)as(ys&lx&vx&zx&Ay&Ly&Gy&Carry).
rewrite Original in Ay;injection Ay as<-;rewrite Lookup in Ly;injection Ly as<-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as<- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QFe.
Module QaYO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN Qaf QeO Qq9 QkI QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS QfM Qad Qae Qkd Qxu QG Qd7 QaX QbX Qbj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNn.
Import QFe.
Theorem Ycu3 {F}(start wrapper:state 64 F):code start=Yi ->reached QG.entry_call start Yh5 wrapper ->exists sys mid ex ef target ev mark after,reached QG.entry_call start system_body sys/\follows_route(seq_second::binding_tail::YIB)system_body sys Yh5 wrapper/\evaluate(Qq9.fresh_tx_call,sys)=(None,mid) /\ Yj ex=Yj mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yj mark=Yj mid/\evaluate(Yep 8 "addr",mark)=(None,after) /\ reached system_body sys(Yoe(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached system_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached system_body sys Yml ready/\follows_route YIB Yml ready Yh5 wrapper/\Yj ready=Yj codefin) /\ (forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YG1 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YG1 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yt6 result owner tab stop ->Yt6 lookup owner tab stop.
Proof.
intros C Site;destruct(YeX _ _ _ _ _ _ system_prefix_to_out C Site)as(sys&At&Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YIB) (Seq Qq9.fresh_tx_call Y80)sys Yh5 wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yml)mid Yml z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfI target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached system_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(Ycu2 _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YDr _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YPO _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydh sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYO.
Module Qd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QgW QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV.
Definition YjF:=match YaM with Seq p _=>p|_=>panLang.Skip end.
Definition Yof:=match YaM with Seq _ p=>p|_=>panLang.Skip end.
Definition Yk2:=match YjF with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaM=Seq YjF Yof/\YjF=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk2.
Proof. split;reflexivity. Qed.
Lemma Ycu4 {F}(s t:state 64 F):code s=Yi ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&H)|(p&u&E&Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaR _ _(proj1 header_excludes_system)q st _ _(YfE _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition Ycu5 {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\ memory t=memory mid/\globals t=globals mid/\reached Yof t sysbody sys.
Theorem Ycu6 {F}(b sys:state 64 F):mapped b ->reached YaM b sysbody sys ->exists en,reached YaM b sysbody en/\globals en=globals b/\memory en=memory b/\memaddrs en=memaddrs b/\(en=sys \/Ycu5 en sys).
Proof.
intros M R;destruct beacon_call_shape as(S&A);rewrite S in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(Ycu4(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(YjF,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached YaM b YjF b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]].
+split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qd5.
Module Qe8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QgW QaX.
Import SourceSemantics.
Import QaT Qbs.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qaj.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QeV QaX Qd5 Qb8 Qaj Qdb.
Definition Yja:=YavE "process_unchecked_system_transaction" Yof.
Definition YCB:=match Yof with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ycu7:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:Yof=Dec(strlit "lasth")One Ycu7(Seq YCB Yja) /\ excludes_site YKa YY7 YCB=true/\YmY no_reads YCB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycu8 {F}(s sys:state 64 F):mapped s ->reached Yof s sysbody sys ->exists at_history,reached Yof s Yja at_history/\reached Yja at_history sysbody sys/\ memory at_history=memory s/\globals at_history=globals s/\memaddrs at_history=memaddrs s/\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S&No&Read);rewrite S in R.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(q&t&E2&Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YCB(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YCB,_)=(None,_) |- _=>pose proof(YgH _(@Yh3 F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom&_&Byte&_)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qe8.
Module QdK.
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
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab.
Definition Y09 {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yj t=Yj mid/\clock t=clock mid/\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t/\reached tail t sysbody sys.
Theorem Ycu9 {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yj en=Yj b/\(en=sys \/Y09 args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(Ycu4(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]].
+split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition Ygk:=match Yja with Seq p _=>p|_=>panLang.Skip end.
Definition Yhd:=match Yja with Seq _ q=>q|_=>panLang.Skip end.
Definition YcuA:=match Ygk with panLang.Call _ _ args=>args|_=>[]end.
End QdK.
Module QaYP.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbs Qac QhI QaI QbY QeV Qi5 QhY QjW Qb8.
Theorem YcuB input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hdr bo,reached QG.entry_call start YaM b/\reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\YK3 b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yctn input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YK3 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(Yctk _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctu start b lower M(Yaa _ _ _ D)Prior Saved Full ltac:(pose proof(Yas _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&u&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)YPr _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPr,_)=(None,_) |- _=>pose proof(Yctv _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfE _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End QaYP.
Module QaYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbs Qva QJ Qaf QT QN QY QaCj QvK QaCk Qav QG QQ Qak Qbj Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW Qfq QuS.
Local Abbreviation site:=YRl.
Example block_before_fork_check:forallb(YaD YKl YSS)(functions guestAst)=true/\ init_spine YKl YSS 13 YpZ=true/\ snd(split_sequence 13 YpZ)=Seq Y91 YEb/\YKl site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcuC {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start site s ->exists u v ret last,reached QG.entry_call start YCD u/\evaluate(YCD,u)=(Some(panSem.Return ret),v) /\ globals last=globals v/\reached YEb last site s/\code last=Yi.
Proof.
intros C Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybdp _ _ 13 YpZ main site s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcSM 13 YpZ main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y91 YEb)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya3 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _ Closed Y91 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y91,x)=(None,_) |- _=>destruct(Ydh x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YCD,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qag Qce QgW QuS QvK QT QN QG QQ QJ Qav Qe3 Qqp Qdc QbH Qaq ProtectedGlobal QaS.
Example block_target_heap_checks:forallb(YaD YKl Qdc.writer_family)(functions guestAst)=true/\ excludes_site Ynb YF1 YEb=true/\check_marks[]YEb=true/\Yg8 YEb=true/\ forallb(fun k=>keeps_key k YF1 YEb)YvF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcuD {F}(start s:state 64 F)key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->List.In key YvF ->YcS6 key s.
Proof.
intros M B At Member;destruct(YcuC start s(proj1 M)At)as(en&mid&ret&last&Reach&Run&Globals&Post&C).
destruct(YcS7 start en mid key ret Member M B Reach Run)as(ptr&Ptr&Low&Floor).
destruct block_target_heap_checks as(Table&NoInit&Marks&Pure&All).
destruct output_floor_checks as(_&Closed&_).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_&_) &Stable) &_) &_) &_) &_).
exists ptr;split.
- rewrite(proj2(Yaf _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Yom YEb last(w2n ptr+24)C _ YKl Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+intros p u args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+change(YaJ(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QaYQ.
Module QA3.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QaM.
Import Qfq Qa6 Qdn QuS QvK.
Definition YcuE key:=forallb(Qag.entry_ok key YF1)(functions guestAst).
Example target_functions_all:forallb YcuE YvF=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcuF key:=keeps_key key YF1 YB7.
Example target_fields_all:forallb YcuF YvF=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcuG key:=keeps_key key YF1 Yev.
Example target_attempt_all:forallb YcuG YvF=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcuH key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb YcuH YvF=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcuI key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb YcuI YvF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcuJ a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qag.entry_ok functions keeps_key YF1 YB7 Yev YvF.
Lemma YcuK key:List.In key YvF ->forallb(Qag.entry_ok key YF1)(functions guestAst)=true/\ keeps_key key YF1 YB7=true/\keeps_key key YF1 Yev=true/\ key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall YcuE YvF))target_functions_all key Member)|split;[exact((proj1(forallb_forall YcuF YvF))target_fields_all key Member)|split;[exact((proj1(forallb_forall YcuG YvF))target_attempt_all key Member)|split;[exact(YcuJ key(strlit "bs") ((proj1(forallb_forall YcuH YvF))target_not_bs_all key Member))|exact(YcuJ key(strlit "heap_ptr") ((proj1(forallb_forall YcuI YvF))target_not_heap_all key Member))]]]].
Qed.
Lemma YcuL(gs:fmap varname(v 64))key(hp bs:word 64):key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End QA3.
Module QBy.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV QY Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import Qdf Qfq Qac Qdn QaYQ QuS QvK QA3.
Definition YcuM {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Theorem YcuN {F}(start s t:state 64 F)ret key:mapped start ->base_addr start=n2w sourceBase ->List.In key YvF ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YcuM t key.
Proof.
intros M Base Member Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YcuD start u key M Base Visit Member)as(ptr&W&Low&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(YcuK key Member)as(Stable&Kept&_&NB&NH).
exists bs,ptr;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yao _ _ Stable(YB7,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(YcuL _ _ _ _ NB NH);exact W.
Qed.
End QBy.
Module QaYR.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qqp Qdc QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qak Qd4 Qc1 Qeq QdD Qjp Qfq QHR.
Lemma YcuO {F} a b(s u:state 64 F):List.forallb(YaD YKl YI1)(functions guestAst)=true ->code s=Yi ->YKl(Seq a b)=false ->excludes_site YKl YI1 a=true ->reached(Seq a b)s YRl u ->exists t,evaluate(a,s)=(None,t) /\reached b t YRl u.
Proof.
intros Early C Off Clean Path;assert(Mark:YKl YRl=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YcuP {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YRl u ->exists buf,FLOOKUP(globals u)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaD YKl YI1)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry YRl u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcuO YgO _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcuO YnI _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcuO Yn3 _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcuO mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcuO YD5 _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTu(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&Within&_&Table).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YkB(YlB(w2n buf+64))u).
{ refine(Yom YGr e(w2n buf+64)Ce _ YKl(proj2 block_record_floor_checks)Marks Writes Floor YRl u T5 eq_refl).
intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exists buf;split;[rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QaYR.
Module QUH.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV QY Qkl Qkb Qab QaS.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import Qdf Qfq Qac QaS Qdn QA3 QBy QkH Qc1 QaYR Qjp.
Definition YcuQ {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem YcuR {F}(start s t:state 64 F)ret key bytes allow:mapped start ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) -> (forall u,reached QG.entry_call start YRl u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaJ(w2n ptr+bytes)(globals u)) ->forallb(Qag.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YB7=true ->key<>strlit "bs" ->key<>strlit "heap_ptr" ->YcuQ t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr&W&bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yao _ _ Closed(YB7,mid)(proj1(YI _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(YcuL _ _ _ _ NB NH);exact W.
Qed.
Theorem YcuS {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YcuQ t YaF 64.
Proof.
intros M B At Run;apply(YcuR start s t ret YaF 64 YsS M At Run(fun u R=>YcuP start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QUH.
Module Qcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QbW QbG Qg8 QaA Qak QQ QY QaW Qdi QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QcW QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdf QaW QfE QbW QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcU7 _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run).
Qed.
Theorem Ym5 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qcd.
Module QaYS.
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
Import QN QT QJ QQ Qcq QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd7 QaX QfM QP8.
Import QaRX QbN Qdy Qak.
Import QaRn.
Import Qha QaS QaHT Qs5 QaO Qag.
Local Abbreviation row s owner tab stop:=(Yt6 s owner tab stop \/YcbI s owner tab stop).
Import Ql1 Qo8.
Definition YcuT:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition YcuU f:=existsb(fun g=>bool_decide(f=g))YcuT.
Example warm_constructor_checks:forallb(Qag.entry_ok(strlit "ts")YcuU)(functions guestAst)=true/\ keeps_key(strlit "ts")YcuU(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaRt QaO.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yh5 last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:YAp(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybr _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(YcbT s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YPe(DecCall bind sh(strlit "htab_new")args tail)Yh5 ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Ymq _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4D(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YcbT(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
*exact(Yao _ _(proj1 warm_constructor_checks) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
*intros a Low;eapply(YbkA(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycch YccI.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YI6 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YI6 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yh5)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_&_&_&Row) (q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End Warm.
End QaYS.
Module QvW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QQ QY QaW QgW QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import QfE QaW Qc4.
Example block_pointer_after_init:forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\keeps_key(strlit "bs")YdE Yev=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YcuV {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ Reach)as Cs.
destruct(YcTr start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yev st Qc4.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yqf fresh_tx_site Yev st sys Qc4.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yaf _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End QvW.
Module QaYT.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import QaRo QaRt QaRX.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
End QaYT.
Module QaYU.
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
Import QN QT QJ QQ Qcq QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd7 QaX.
Import QbN Qdy Qak.
Import QaRn.
Import Qha QaS QaHT Qs5 Qag Qo8 QaRt QaO QvW QNn Q4E.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s/\Ya s(strlit "m")msg/\YaJ(w2n msg)(globals s) /\YG1 s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yh5 last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:YAp(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybr _ _ _ _ E)as(L&G);destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_);apply(More u last);[|exact Tail];split;[exact(YI _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];apply(Ycty s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->unique_route(binding_tail::ds)YPe(DecCall bind sh(strlit "htab_new")args tail)Yh5 ->warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M&Msg&Hp&R)(q&u& [= <-] &Edge&Tail).
destruct(Ymq _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+eapply(Y4D(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+destruct Hp as(hp&P&Floor&Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Ycty(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
*exact(Yao _ _(proj1 QvW.block_pointer_after_init) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
*intros a Above Low;eapply(YbkA(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Ycch YccI.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second] (DecCall(strlit "aa")One(strlit "htab_new")(YI6 20 4) (Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa"))) (DecCall(strlit "ak")One(strlit "htab_new")(YI6 52 4) (Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yh5)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q&u& [= <-] &Edge&_& <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<-;exact Row end.
Qed.
End BlockWarm.
End QaYU.
Module QaYV.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qac QhI QbY QaYP Qd5 Qaz Qcd.
Theorem YcuW input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists first buf,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\YcO first buf/\ (first=sys \/Ycu5 first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(YcuB input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b&hdr&bo&Visit&Next&Bo&Low& (hp&Ptr&End&Hi) &Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycu6 b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&G&Mem&Dom&Which).
assert(T:YcO first hp)by(apply(YqT b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(Ym5 input ctxt s0 k first _ first D R(reached_root _ _))as(owner&B&K).
destruct T as(bs&tab&Bs&Slot&Lo&Gap&Fit&_&Tight&Empty);rewrite Bs in B;injection B as<-.
exists first,(YE bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.
End QaYV.
Module Q85.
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
Import QhI QbY Qnb.
Definition YcuX(buf b:word 64)(len:N):=b=buf/\len=64.
Definition YcuY {F}(s:state 64 F)(owner buf:word 64):=88<=w2n buf/\exists bs tab,YzY s owner bs tab(YcuX buf).
End Q85.
Module QaYW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Q85.
Definition YcuZ {F}(s:state 64 F):=exists hp buf,Yn s hp/\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\YcuY s hp buf.
End QaYW.
Module QaYX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QhU Qan QNn Q9T.
Theorem Ycua {F}(s t:state 64 F)buf bs block hp ret:mapped s ->YG1 s buf bs block ->Yn s hp ->w2n hp<=w2n Yy ->w2n buf+24<=w2n hp ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) -> (forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs&Slot&Low&Gap&Fit& [Empty|Live])H Hi Len Run.
- destruct(YcQY s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_&_&Keep);split;intros;apply Keep;lia.
- destruct(Yp7 s t bs block ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Addr&T&K&V&Call).
change(YJV(Yj s)buf block 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YG)by(vm_compute;discriminate).
split;intros;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
+refine(YbmY en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
*right;split;[unfold YlI;lia|split;[exact Ready|repeat split;intros;lia]].
*unfold YoY,YU;repeat split;lia.
*unfold YD;lia.
+eapply(YcQM en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QaYX.
Module QPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qde Qae Qad Qab Qau QgU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Qrz QgU.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QhU QNn QaNx Qnb QaNw QaYX.
Lemma Ycub {F}(s:state 64 F)cap hp bs tab owns:YzY s cap bs tab owns ->w2n cap<=w2n hp ->YzY s hp bs tab owns.
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k&n&o&h&L&H&E&Min&Ak&An&Ao&End&Sep)|(k&n&o&h&pos&next&Sep&R&Range&Count&Min&Ak&An&Ao&End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem Ycuc {F}(s t:state 64 F)cap bs tab hp ret owns:mapped s ->YzY s cap bs tab owns ->w2n cap<=w2n hp ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YD b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs&Slot&Low&Gap&Fit&Apart&Rows).
destruct(Yp7 s t bs tab ret(proj1 M)Bs Slot Run)as(en&fin&rv&actual&Entry&Exit&_&T&K&V&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
change((YBI(Yj s)cap tab 20 24 owns \/YJk(Yj s)cap tab 20 24(Yxb owns tab 24)))in Rows;rewrite<-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks&ns&ord&half&L&Hd&E&Half&_&_&_&_&Sep)|(ks&ns&ord&half&pos&next&Sep&R&Range&Count&Half&_)].
- refine(YbmY en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(YbmY en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold YlI;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QPX.
Module QaYY.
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
Import QN QT QJ QaT Qc4 Qq9 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 Qag Qav QiZ.
Example fresh_call_visible:forallb(YaD fresh_tx_site Ynx)(functions guestAst)=true/\ keeps_key(strlit "bs")YdE Qc4.fresh_tx_call=true/\ forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaYY.
Module QaYZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO Qcq QaT Qde QfT Qae Qad Qab QaL QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe7 QhU Qeg.
Theorem Ycud {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->YCS s owner src frontier(Build_record_table 8 20 24 32) ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot&Sh&First)Key Mark.
destruct(Ymj s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YBI(Yj s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))YBT)in First;rewrite<-Entry in First.
destruct First as(ks&ns&ord&half&Lay&Head&Empty&Min&_&_&_&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YbXP en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&_).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YD base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmY en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold YoY,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YD;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem Ycue {F}(s t:state 64 F)owner hp src frontier key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->Yan s owner 8 src ->YJV s frontier src 20 24 ->w2n src+88<=w2n frontier ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(Ymj s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YJV(Yj s)frontier src 20 24)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YD base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmY en fin src ks ns ord pos 20 24 cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold YlI;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold YoY,YU;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YD;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End QaYZ.
Module QBM.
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
Import QN QT QU QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qic QaL QpZ Qdr QJ QaM Q0c Qvg QeO QaB Qab.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma Ycuf {F} root(start s t:state 64 F)owner tab target ret:reached root start optional_tail s ->code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 16 tab ->YeB s tab ->Ya s(strlit "addr")target ->evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->exists m z f v,Ya m(strlit "addr")target/\Yj m=Yj s/\evaluate(Yep 8 "addr",m)=(None,z) /\reached root start(Yoe pre)z/\evaluate(Yoe pre,z)=(Some(panSem.Return v),f) /\Yj t=Yj f.
Proof.
intros At C G Field Empty K Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _ At Run)as(vs&p&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Final).
change(extra.OPT_MMAP(eval s)[YcQV(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(YZf s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ysl st mid val C Get)as Frame;pose proof(Ybn5 st mid tab target val C eq_refl eq_refl Empty Get)as ->end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya after(strlit "addr")target)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(YcVV root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m&f&v&Pre&Key&E&Body&Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaG(Yep 8 "addr")_ _ _ _ eq_refl Body)as(z&Mark&Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QBM.
Module Qkt.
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
Import QN QT QU Qax QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ Qbj QeO QaB Qq9 Qvg.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak Qc7 QaM.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem YqK {F} root(start s t:state 64 F)addr val:reached root start block_lookup_tail s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start after_block_read before/\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ysl st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaG record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call after_block_read)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydh after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Qkt.
Module QaYa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QT Qbq Qc6 QaS Qfs QjR.
Definition Ycug:=Ybkz++[strlit "htab_set"].
Definition Ycuh:=fold_left YrI Ycug YPq.
Example mark_heap_checks:arena_check Ycuh(Yep 8 "addr")=true/\ arena_check Ycuh(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycui {F} low p:arena_check Ycuh p=true -> @Yb6z(YaJ low)F p.
Proof.
intros Check;refine(Yqo _(Yts low)_ _ _ Check).
exact(Yp4 YrI(@YtF(YaJ low)F) (@YE3(YaJ low)(Yts low)F)Ycug YPq(YbJn low)).
Qed.
End QaYa.
Module QaYb.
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
Import QG QN QT QJ QQ Qac Qad Qae QeZ QaT Qa0 Qc4 Qq9 QeO Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qei.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QyI.
Lemma Ycuj {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPJ start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QyI.YcbG mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End QaYb.
Module Q7M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaj Qbf QJ Qic QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None|_=>None end.
Theorem YP0 {F} (Env:@read_env F allow)mark p target:find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yi ->evaluate(p,s)=(Some(panSem.Return val),t) ->Yx t=Yx s \/exists en last,reached p s target en/\evaluate(target,en)=(Some(panSem.Return val),last) /\ Yx en=Yx s/\Yx t=Yx last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;try(lazymatch type of Found with Some _=Some _=>injection Found as<-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+injection Run as -> <-;left;exact(YdJ _ Env p1 Check _ _ _ C One).
+pose proof(YdJ _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en&last&At&Tail&Before&After)].
*left;exact(eq_trans Same Data).
*right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YMU _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&z&u&Args&Lookup&_&Call&Post&Tail&Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in*end.
assert(B:Yx bound=Yx s)by exact Data.
assert(E:Yx t=Yx u)by exact(f_equal(@Yx F)Exit).
assert(Cb:code bound=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en&last&At&Ev&Before&After)].
+left;now rewrite E,Same,B.
+right;exists en,last;split;[exact(reached_trans _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition Ycuk(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition Ycul:=match find_read_prefix(arithmetic_reader 8)Ycuk(Yh guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)Ycuk(Yh guestFn_get_code)=Some Ycul/\Ycuk Ycul=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q7M.
Module QQJ.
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
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QyI QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Definition YJD:=match Ycul with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:Ycul=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(Yep 40 "k")YJD) /\ arithmetic_read_only(arithmetic_reader 8)YJD=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycum {F}(s t:state 64 F)hp owner tab stop buf ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yn t hp/\(Yt6 t owner tab stop \/YcbI t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- split;[unfold Yn;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(YcbK _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcbK _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcbM entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Yt6 u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QyI.YcbG u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Om:YcbI mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yn;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(YcbL _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Write)as(_&_&Bm&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QQJ.
Module QjP.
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
Import QG QN QT QJ QQ Qac Qad Qae QeZ QaT Qa0 QaKc Qc4 QaA Qq9 QeO Qab QU Qan Qe7 QmJ Qar Qag Qai Qcc QiZ Qei.
Import words.
Import QN QT QJ QG QQ QeO QaT Qae Qad Qab QU QiP Qe7 QaYZ QEv Qy4 Qag QaYY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcN Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s/\be t=be s/\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:block_prefix_frame s t hp ->w2n limit<=w2n hp ->YcO s limit ->YcO t limit.
Proof.
intros(G&Dom&End&Mem)Fit L;apply(YqT s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ys3 {F}(start s t:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists base,Yn s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:YZ s).
{ refine(Yld fresh_tx_site start s Qc4.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base&fp&sp&Ptr&Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call M B eq_refl Site)as(other&H&Low&Fit&Al).
change(Yn s base)in Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof Run as Whole.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcFT en z base v Ms Hp(conj Low Fit)Exec)as(Ts&_)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yao _ _(proj2(proj2 fresh_call_visible)) (Qc4.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDu en z v a Ms Exec base fp sp Ptr Ord End)as(h&_&_&_&Keep);exact Keep end.
Qed.
Lemma Ycun {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPJ start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yao(strlit "bs")setter_member(proj1(YcRv _(or_intror eq_refl))) (Yep 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycud mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjP.
Module Q6s.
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
Import QhU QyI QaX QEv Qag Qy4 Qai QaYZ QaYb.
Import QjP Qan Qnb QaO0.
Lemma Ycuo {F}(s t u:state 64 F)hp:block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G&D&B&M)(G' &D' &B' &M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma Ycup {F}(s t:state 64 F)owner cap bs tab owns:block_prefix_frame s t owner ->w2n cap<=w2n owner ->YzY s cap bs tab owns ->YzY t cap bs tab owns.
Proof.
intros(G&D&B&M)Bound Rows;pose proof Rows as(_&_&Floor&_).
apply(YcUO s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YG)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Ycuq {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yep 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ys3 start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycuj start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycun start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yj mark)(Yj after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycuo sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
apply(Ycuo sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yao(strlit "bs")setter_member(proj1(YcRv _(or_intror eq_refl))) (Yep 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycue second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yan(Yj second)base 8 src);rewrite Frame;exact Slot|change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q6s.
Module Qt3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX.
Lemma Ycur {F}(s t:state 64 F)hp bs tab owns:YzY s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YzY t hp bs tab owns.
Proof.
intros(B& (D&Slot) &Floor&Gap&Fit&Sep&Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YQC s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YcUM s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qt3.
Module QOl.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qaa QaK QaO QaZ QaB QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ycus(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition Ycut(p:prog 64):=forall F(s t:state 64 F)bs offset a,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->globals t=globals s/\ locals t=locals s/\ memory t a=memory s a.
Lemma Ycuu off e:off<72 -> (forall F(s:state 64 F)offset,Ya s(strlit "offset")offset ->exists w,eval s e=Some(ValWord w)) ->Ycut(panLang.Store(Ycus off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ycus off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ycus eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w&V).
destruct(Ybr _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma Ycuv g p q:Ycut p ->Ycut q ->Ycut(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ycuw p q:Ycut p ->Ycut q ->Ycut(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y).
destruct(P _ s u bs off a B O Room X)as(G&L&M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H&J&K).
split;[congruence|split;congruence].
Qed.
Definition Ycux:=match Yh guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma Ycuy:Ycut Ycux.
Proof.
apply Ycuv;[apply Ycuw|apply Ycuv].
- apply(Ycuu 56);[reflexivity|intros;eexists;reflexivity].
- apply(Ycuu 64);[reflexivity|intros;eexists;eassumption].
- apply(Ycuu 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as<-;auto.
Qed.
Lemma Ycuz {F}(s t:state 64 F)bs off a v:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->w2n bs+72<=w2n a ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->globals t=globals s/\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaG Ycux(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u&Stores&Tail).
destruct(Ycuy _ s u bs off a B O Room Stores)as(G&L&M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-;auto.
Qed.
End QOl.
Module QaYc.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qab QaM QJ QN Qaf QeO Qq9 QkI QY QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaS QfM Qad Qae Qkd Qxu QG QaX QbX Qbj.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNn.
Import QFe QaNd.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition Ycv0:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YL1:=match Ycv0 with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition Y7b:=[seq_second;binding_tail].
Theorem Ycv1 {F}(start sys wrapper:state 64 F):code start=Yi ->reached QG.entry_call start checked_body sys ->follows_route YcSC checked_body sys YT9 wrapper ->exists mid ex ef target ev mark after,reached QG.entry_call start checked_body sys/\follows_route(seq_second::binding_tail::Y7b)checked_body sys YT9 wrapper/\evaluate(Qq9.fresh_tx_call,sys)=(None,mid) /\ Yj ex=Yj mid/\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\ Ya sys(strlit "target")target/\Ya mark(strlit "addr")target/\Yj mark=Yj mid/\evaluate(Yep 8 "addr",mark)=(None,after) /\ reached checked_body sys(Yoe(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result/\ exists lookup codefin cv,reached checked_body sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ (exists ready,reached checked_body sys YL1 ready/\follows_route Y7b YL1 ready YT9 wrapper/\Yj ready=Yj codefin) /\ (forall low,mapped ex ->YaJ low(globals ex) ->YaJ low(globals lookup)) /\ (forall hp limit bs tab,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YG1 result limit bs tab ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\YG1 lookup limit bs tab) /\ (forall hp,mapped ex ->Yn result hp ->w2n hp<=w2n Yy ->exists next,Yn lookup next/\w2n hp<=w2n next<=w2n Yy/\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result/\be lookup=be result/\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\ forall hp owner tab stop,mapped ex ->Yn ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yt6 result owner tab stop ->Yt6 lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::Y7b) (Seq Qq9.fresh_tx_call Ycv0)sys YT9 wrapper)in Steps.
destruct Steps as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YL1)mid YL1 z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as EntryCall;destruct E as(vs&Args&L&Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_&&_)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfI target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>assert(ExtPath:reached checked_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);destruct(Ycu2 _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark&after&result&suffixVal&lookup&codefin&cv&K&Same&Mark&LocalSuffix&Tail&LookupVisit&CodeRun&CodeKey&ExitFrame&Credit&Slice&Memory&Carry);pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;pose proof(YDr _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;pose proof(YPO _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>destruct(Ydh sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaYc.
Module QT0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QhU Qkk Qnl QNn QaNy.
Definition YTy {F}(s:state 64 F)(owner tab stop ct ce:word 64):=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 8 tab/\ w2n owner+72<=w2n tab/\w2n tab+88<=w2n ct/\w2n ct+88<=w2n ce/\w2n ce<=w2n stop/\ YJk s stop tab 20 24(YcUK ct ce).
Lemma Ycv2 {F}(s t:state 64 F)owner tab stop ct ce:YTy s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->YTy t owner tab stop ct ce.
Proof.
intros(Ts&Slot&O&T&C&H&ks&ns&ord&half&pos&next&Ex&Ready&Count&Twice&Min&Ak&An&Ao&End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(Ybmg s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YlI;lia)Dom Byte).
intros seg len a Member(Lo&Hi).
pose proof Ready as((Lay&_) &_);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF&NE&_) &KF&KE&_).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QT0.
Module QJh.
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
Import Qa6 Qbd QbW QbG Qg8 QaA Qak QQ QaW Qdi QgW QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QaW QfE QbW QBy QA3 QtV QuS QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Theorem Ycv3 input ctxt s0 k st key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->List.In key YvF ->YcuM st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcuN start _ _ _ key M(Yaa _ _ _ D)Member E Run).
Qed.
Theorem Ycv4 input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcSL start sys ptr C Root Ptr)as(key&Member&Target).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycv3 input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YN _ _ C _ _ Visit)as Cs;destruct(YcuK key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yaf _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QJh.
Module QvZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 QbW QbG Qg8 QaA Qak QQ Qdi QaX QG.
Import SourceSemantics.
Import Qac Qah QcW Qcq QaT QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn QcN QaNq Qaz Qbz.
Theorem YDq input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\YcO st buf.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcTy _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run)as(owner&lo&buf&G&Buf&Low&tab&stop&First& (Slot&Foot&Empty) &High&_).
destruct(YcTv start _ _ _ M(Yaa _ _ _ D)E Run)as(bs&Bs&Sb);rewrite G in Bs;injection Bs as<-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YcU7 _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run)as(bs&Bg&K);rewrite G in Bg;injection Bg as<-;rewrite Buf in K;injection K as Eq.
assert(T:YBI last buf tab 20 24 YBT)by(apply(YQC _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite<-Eq;split;[lia|exact T]].
Qed.
Import QbW.
End QvZ.
Module QaYd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QbW QbG Qg8 QaA Qak QQ QaW Qdi QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QcW QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QaW QfE QbW QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcU7 _ _ _(path_mapped _ _ _ _ M E) (YbLb input ctxt s0 k D _ E)Run).
Qed.
Import QJh QvZ QvW.
Theorem Ycv5 input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YDq input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Ycv4 input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(YcuV start sys M(Yaa _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYd.
Module QaYe.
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
Import Qho QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Qag Qy4.
Import Parameters.
Import alignment.
Import QaX QEv.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QhU QpN QaNw QeO.
Theorem Ycv6 {F}(s t:state 64 F)owner tab hp key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yan s owner 8 tab ->88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->YJV s hp tab 20 24 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+27<=w2n tab ->evaluate(Yep 8 "addr",s)=(None,t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yan t owner 8 tab/\YJV t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(Ymj s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en&fin&v&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
change(YJV(Yj s)hp tab 20 24)in Live;rewrite<-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,Yxu en tab ks ns ord 20 24 cap pos next ->YpU tab hp ks ns ord cap 24 key 20).
{ apply(YcUC en hp tab key Older ltac:(lia)). }
destruct(YbmW en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YlI;lia)eq_refl Qe Me T K V Body)as(stop&Stop&As_&Limits&Lf).
exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yao(strlit "ts")setter_member(proj1(YcRv _(or_introl eq_refl))) (Yep 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YJV(Yj t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D&Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yl in*;rewrite<-Cell;change(memory(Yj t)(owner+n2w 8)%w=memory(Yj s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End);pose proof Ready as((Lay&_) &_);pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmY en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+right;split;[unfold YlI;lia|split;[exact Ready|repeat split;intros;lia]].
+unfold YoY,YU;repeat split;lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaYe.
Module QaYf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau Qe7 QaNv QNn QaNw Qnb QaNx QaNz QaO0.
Definition Ycv7(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=prior b n \/YcUN owner hp b n.
Lemma Ycv8 {F}(s:state 64 F)owner hp bs tab prior:YzY s owner bs tab prior ->YzY s owner bs tab(Ycv7 prior owner hp).
Proof.
intros(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_&_&Above&_)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
+left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Lay as((_&NE&_) &_&KE&_);unfold YoY;repeat split;right;lia.
+right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_&_&Above&_)];[exact(Sep b n P)|].
pose proof Ready as((Lay&_) &_);pose proof Lay as((_&NE&_) &_&KE&_);unfold YoY;repeat split;right;lia.
Qed.
End QaYf.
Module QaYg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO Qcq QaT Qde Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA Qv1.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QyI QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe.
Lemma Ycv9 {F}(s t:state 64 F)row name owner tab stop key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YCS s owner tab stop row ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->Yeh s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot&Fit&Empty)Key Run.
destruct(Ymj s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YBI(Yj s)stop tab(record_key_size row)(record_stride row)YBT)in Empty;rewrite<-Entry in Empty.
destruct Empty as(ks&ns&ord&half&Lay&Head&Zero&Min&Ak&An&Ao&End&_).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
intros a Where;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
refine(YbdC en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma YcvA {F}(s t:state 64 F)hp bs bt owns buf:YzY s hp bs bt owns ->owns buf 64 ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YzY t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YcUF s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem YcvB {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YzY s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YzY t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(YcvA s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YcvA s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(YcbK _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcUG entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;pose proof(YcbM entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&_)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Yt6 u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QyI.YcbG u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YzY u limit bs bt owns)in Lz.
assert(Fr:=Ycv9 u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YzY mid limit bs bt owns)by(apply(YcUF u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:YcbI mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(YcvA mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem YcvC {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YzY s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YzY t hp bs bt owns.
Proof. exact(YcvB s t hp owner tab stop buf ret bs bt owns hp). Qed.
End QaYg.
Module QaYh.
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
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QyI QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0.
Theorem YcvD {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YTy s owner addr limit tab stop ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YTy t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply(Ycv2 s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YTy en owner addr limit tab stop)by(apply(Ycv2 s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(YcbK _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcbM entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Around);assert(Lz:YTy z owner addr limit tab stop)by(apply(Ycv2 entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Yt6 u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QyI.YcbG u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
change(YTy u owner addr limit tab stop)in Lz.
assert(Fr:=Ycv9 u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm&_&Bm&_).
assert(Lm:YTy mid owner addr limit tab stop).
{ apply(Ycv2 u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:YcbI mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(Ycv2 mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Bt&_).
destruct(evaluate_invariants _ _ _ _ Make)as(_&_&Bz&_).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaYh.
Module QaYi.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QZJ QUu QJ QT.
Definition YcvE f:=bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "key_to_nibbles").
Definition YcvF f:=account_writer f&&negb(YcvE f).
End QaYi.
Module QhW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7 Qf5 Qdb Qbf QfM QZJ QcI Qdx QbK Qaq Qaf Qag Ql1.
Definition YcvG f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition YcvH f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:Yfm YmL(call_frame_check YcvG YcvH 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YcvI:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yr6 f:=existsb(fun g=>bool_decide(f=g))YcvI.
Example witness_ts_check:forallb(Qag.entry_ok(strlit "ts")Yr6)(functions guestAst)=true/\keeps_key(strlit "ts")Yr6 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YcvJ {F}(s:state 64 F)(a:word 64):= (forall p f args,YcvG f=true ->YJ p f args ->YcR after_block_read s(YnW a(memory s a))p f args) /\ (forall p st f args b ls rt,reached after_block_read s p st ->YJ p f args ->YcvH f=true ->QJ.entry_call st f args b ls rt ->YfJ b(set_locals ls(dec_clock st))a).
Lemma YkW {F}(s t:state 64 F)a rv:code s=Yi ->YcvJ s a ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem&Spatial)Run.
assert(P:Yez after_block_read s(YnW a(memory s a))after_block_read).
{ apply(YAr after_block_read s(YnW a(memory s a)) (YyH a(memory s a))YmL(call_frame_check YcvG YcvH 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(YyH a(memory s a)u z);[|exact In].
exact(YdJ _(@Yh3 F)q Pure u z o(YN _ _ C _ _ Site)E).
- intros p f args Good Here;exact(YbqJ YcvG YcvH 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem YcvK {F}(s t:state 64 F)owner tab stop rv:mapped s ->Yt6 s owner tab stop -> (forall a,(a=(owner+n2w 40)%w \/exists off,off<=80/\a=(tab+n2w off)%w) ->YcvJ s a) ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->Yt6 t owner tab stop.
Proof.
intros M(Ts& (D&Handle) &Fit&Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yao(strlit "ts")Yr6(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YkW s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YQC s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YkW s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End QhW.
Module QHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YcvL name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QHp.
Module QzT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaQ Qav Ql1 Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkl QhA.
Local Abbreviation deploy:= (Yh guestFn_account_deployable).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YcvM args:=YcOU Yt1 args||YcOU block_reads args.
Definition YcvN(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJi f&&negb(YcvM args) |_=>false end.
Definition YcvO:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition YcvP f:=existsb(fun g=>bool_decide(f=g))YcvO.
Example deploy_set_sites_checked:forallb(YaD YcvN YcvP)(functions guestAst)=true/\ excludes_site YcvN YcvP deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End QzT.
Module QHL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QJ QiB Qav QT Qlc Qf7.
Open Scope N_scope.
Local Opaque evaluate.
Import QiZ QCr QzZ Qdc.
Example decoder_call_writers:forallb(YaD YJK Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaD YJK Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaD YJK Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QHL.
Module QaYj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QiB QT Qlc.
Open Scope N_scope.
Local Opaque evaluate.
Import QaQ QtU Qa1B Q5z QaV QaMu Qar QAE QU7 QaMv QaMw Qbo QC8.
Theorem YcvQ {F}(s t:state 64 F)f args b ls sh r hp fp sp:List.In f YcP5 ->mapped s ->YaH s hp fp sp ->YbD hp fp sp ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\ YSq s t(w2n hp).
Proof.
intros In M Ptr Ord(vs&Args&L&Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YcP4 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QtU.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaHR vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbD in Ord;lia]].
- destruct(Y0d vs b ls sh L en en t hp fp sp v F0 Run)as(_&O&P& (Dom&Endian&Low) &Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbD in Ord;lia]].
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qak.Yal s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YbBo en t hp fp sp v M Ptr Ord Run)as(count&_&_&Inc&P&O&Low&Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma YcvR {F}(s t:state 64 F)hp fp sp r:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(YcOy,s)=(r,t) ->YaX r ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\ YSq s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YcOy,YagK in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
exact(YcvQ s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcP7;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcP4 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End QaYj.
Module QaYk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QG QiB Qav Qaq Qaf QT QU Qlc.
Open Scope N_scope.
Local Opaque evaluate.
Import QEr Qbs Qak QaN QaQ.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QEr QC8 QaMx.
Import asm.
Import panLang.
Import QaN3 QaN2 QaN1 Qaa QaN4.
Theorem YcvS {F}(start s u:state 64 F)p xs b ls rt q out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->Ya(set_locals ls(dec_clock s))YLR out ->reached b(set_locals ls(dec_clock s))q u ->YcPV q=true ->exists x len,code x=Yi/\reached YcPg x q u/\Ya x YLR out/\w2n out+56<=scratchStart/\ eval x YcPX=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(YcPd en u q C Visit Mark)as(st&z&Region&Guard&Tail).
pose proof(YN _ en C _ _ Region)as Cs;destruct(YcPe st z Cs Guard)as(-> &len&Len&Fit).
destruct scan_prefix_shape as(Shape&Clear&Reset&End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YcOv st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YcP9 start s st p xs decoder_body ls rt YcOv M Base At Here Enter ClearAt eq_refl)as(out' &Out&Ext).
assert(EntryOut:Ya st YLR out)by(unfold Ya;rewrite(YcP1 en st YcOv C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as<-.
destruct(YcPi _ _ _ _ _ Cs Clear Tail Mark)as(mid&Z&After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YcPi _ _ _ _ _ Cm Reset After Mark)as(x&Init&Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached YcPg x q u).
{ destruct(Ya3 _ _ _ _ Last)as[(Eq&_)|(a&y&Edge&More)].
{ rewrite<-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(YcPg,_)=_|- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaR _ _ no_nested_lane YcPh y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YLR \/k=strlit "f1" ->FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k YcPf=true/\framed k YcOv=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybg k YcPf(proj1 Bind)mid x None Init Logic.I);exact(Ybg k YcOv(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YcPj st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma YcvT {F}(s t:state 64 F)e out len i dst:code s=Yi ->Ya s YLR out ->w2n out+56<=scratchStart ->eval s YcPX=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_&Body&_&_&End).
rewrite Body in At.
destruct(YcPt _ _ _ _ _ _ _ At eq_refl)as(pos&Pos&Mid).
rewrite(YcPq s len i Len I)in Pos;injection Pos as<-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in*.
assert(O:Ya mid YLR out)by(unfold mid,YLR,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcPt _ _ _ _ _ _ _ Mid eq_refl)as(lp&Lp&Seq).
change(eval mid YcPm=Some lp)in Lp;rewrite(YcPs mid out pos O P)in Lp;injection Lp as<-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in*.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,YcPn=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya3 _ _ _ _ Seq)as[(Bad&_)|(a&z&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ More)as[(_&Eq)|(a&z&Bad&_)];[symmetry;exact Eq|].
destruct Put as(rhs&Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(YcPn,_)=_|- _=>assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaR _ _ no_nested_lane YcPo z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as<-.
assert(Small:w2n pos<32)by exact(YcPr len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.
Theorem YcvU {F}(start s:state 64 F)p args b ls rt out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))YLR out ->forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst/\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(YcvS _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)as(x&len&Cx&Scan&Out&Ext&Len&Bound).
destruct(YcPp x u _ out len Cx Out Len Scan eq_refl)as(entry&i&Ce&In&V&L&I&Active).
exact(YcvT entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QaYk.
Module QHS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QQ QJ QG QiB Qaq Qaf QcI QT QU Qlc.
Open Scope N_scope.
Local Opaque evaluate.
Import QEr QdS Qak QaQ.
Import asm.
Import lemmas.
Import panLang.
Import Qaa QC8 QEr QaMw QaMx Qdx Qdb Qac QZJ QaV QbK Qbo Qs5 Qbf Qaj Qar.
Import panLang.
Import QbP QaMy QaYj QaYk QAl Qa9z Qre Qbe Qmx.
Definition YcvV {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaH s hp fp sp/\ YbD hp fp sp/\w2n a+8<=w2n hp.
Lemma YcvW {F}(u z:state 64 F)a:globals z=globals u ->YcvV u a ->YcvV z a.
Proof. intros G(hp&fp&sp&P&O&B);exists hp,fp,sp;split;[unfold YaH in*;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcvX {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YBY ->YiN start key) ->let en:=set_locals ls(dec_clock s)in Ya en YLR out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvV en addr ->evaluate(b,en)=(r,t) ->Yah r ->YcvV t addr/\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>YcvV u addr/\ YnW addr(memory s addr)u).
assert(Same:forall u z,Yx z=Yx u ->P u ->P z).
{ intros u z E(Room&Cell);split;[exact(YcvW u z addr(f_equal snd E)Room)|exact(YyH addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->YcOw q=true ->Ya u YLR out).
{ intros q u V G;unfold Ya;rewrite(YcP1 en u q C V G);exact Out. }
assert(Caught:Yez decoder_body en P YcOy).
{ intros u o z Visit[(hp&fp&sp&Ptr&Ord&Hi)Cell]E Good.
destruct(YcvR u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold YnW in*;rewrite Low by lia;exact Cell]. }
assert(Keep:Yez decoder_body en P decoder_body).
{ refine(YAr decoder_body en P Same YcPF YcPG _ _ decoder_body decoder_plan).
- intros q Check;unfold YcPF in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(YdJ _(@Yh3 F)_ Pure _ _ _(YN _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YcPE in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i&In&Eq);apply bool_decide_spec in Eq;subst e.
destruct(YcPS start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w& ->).
rewrite(YcPA u out i(KeepOut _ _ Visit eq_refl))in D;injection D as<-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yq in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(Yaea e0 u val Scalar V)as(w& ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(YcvU _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,YnW in*;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as<- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as<- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YEB _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
*apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcP7 u z _ o(YN _ en C _ _ Visit)E Good).
*apply bool_decide_spec in Clear;rewrite Clear.
refine(YbNH _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E Good;pose proof(YN _ en C _ _ Visit)as Cu.
destruct Call as(vals&Values&Lookup&T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite Y0m in Lookup.
cbn[YcOu extra.OPT_MMAP]in Values;rewrite(YcPA u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as<-.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(Yn9 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(YcvW u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YbSd st z _ Cu E)end|exact(proj1 Prior)]|].
unfold YnW;lazymatch type of E with evaluate(_,?st)=_=>pose proof(YbSc st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)ltac:(rewrite Yq by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yq by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YcPG in Name;apply existsb_exists in Name as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp&fp&sp&Ptr&Ord&Hi)Cell].
destruct(YcvQ u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next&Pz&Oz&Inc&_&_&Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold YnW in*;rewrite Low by lia;exact Cell]. }
assert(Flow:YaX r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow||contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.
Theorem YcvY {F}(start s t:state 64 F)p args b ls rt r addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YBY ->YiN start key) ->let en:=set_locals ls(dec_clock s)in Ya en YLR out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvV en addr ->evaluate(b,en)=(r,t) ->Yah r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(YcvX start s t p args b ls rt r addr out M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.
Theorem YcvZ {F}(start s t:state 64 F)p args b ls rt ret addr out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt -> (forall key,List.In key YBY ->YiN start key) ->let en:=set_locals ls(dec_clock s)in Ya en YLR out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->YcvV en addr ->evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(YcvY start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QHS.
Module QaYl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QgE QbX Qda QaM.
Definition after_open_site:=Seq preparation prepared.
Import QbW QaEv Q33 Qzg Qzr Qai QQ.
Import Parameters.
Theorem Ycva {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists msg,Ya s(strlit "msg")msg/\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_&B&D).
destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&A).
destruct(YkM _ _ _ _ _ A C R eq_refl)as(u&Ready&Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(YkM _ _ _ _ _ B C Ready eq_refl)as(v&Skip&Next);unfold YQY in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(YkM _ _ _ _ _ D C Skip eq_refl)as(x&Open&Call).
pose proof(YN _ _ C _ _ Open)as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&L&_)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(YfI msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _|- _=>destruct H as(_&_&_&Tick);lia end. }
destruct(YbeO start x m C Open Vmsg)as(proc&Eq&Visit&Ptr&_).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YcTK start proc m(lower+1)M(YNg start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
Qed.
End QaYl.
Module QaYm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QbW QaW QcT Qav QDJ QCr Qax Qae Qad QU Qdc QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHp Qc7 QdC Qfm.
Lemma Ycvb {F} mark parent(wrapper u:state 64 F)q:Yq5 mark parent ->excludes_site(Yiw mark(YjT mark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->collect_sites(YjT mark)after_block_read=[] ->code wrapper=Yi ->reached after_block_read wrapper q u ->mark q=true ->exists x,reached after_block_read wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygm mark _ _ D P after_block_read wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C Visit Here)as I.
unfold Ye1 in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNe(YjT mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Ycvc {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=YcvL name n seq in Yq5 mark seq ->Yq5 seqmark bind ->excludes_site(Yiw mark(YjT mark))(fun _=>true)after_block_read=true ->excludes_site(Yiw seqmark(YjT seqmark))(fun _=>true)after_block_read=true ->mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaD allocmark Qdc.writer_family)(functions guestAst)=true) ->collect_sites(YjT mark)after_block_read=[] ->collect_sites(YjT seqmark)after_block_read=[] ->YFd after_block_read=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper call caller ->exists dst,Ya caller name dst/\w2n base<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(Ycvb mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Ycvb seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yqf allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,YcvL in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yey in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(Yd8 st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Theorem Ycvd {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper YMO caller ->exists dst,Ya caller(strlit "h")dst/\w2n base<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(Ycvc wrapper caller base YMO hash_tail(strlit "h")32 hash_site YbqB YbqC);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem Ycve {F}(wrapper caller:state 64 F)base:code wrapper=Yi ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper Yw0 caller ->exists dst,Ya caller(strlit "a")dst/\w2n base<=w2n dst/\w2n dst+56<=w2n Yy.
Proof.
apply(Ycvc wrapper caller base Yw0 decode_tail(strlit "a")56 YJK YcOg YcOh);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaYm.
Module QaYn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaY Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qan QG Qlc Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav QY Qae Qad.
Import alignment.
Import Qan Qig.
Import panLang.
Import Qzx QiB QDJ QDB Qfe QgF QaQ QaY Qmx.
Import list.
Import extra.
Import QaEq QZJ QbK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qaq QiB Qav Qae QG QY QQ Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad QgV Qzx QbK QZJ QaH Qig Qae.
Import SourceSemantics.
Import QZJ QbK QY Qmx Qaq.
Import QaYm Qc7.
Example only_witness_hash:forallb(YaD YbqD YpK)(functions guestAst)=true/\excludes_site YbqD YpK after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YJ p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaR _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbqD ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Ycvf {F}(start en:state 64 F)base addr p args initial:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->w2n YG<=w2n addr ->YJ p(strlit "keccak256")args ->YcR after_block_read en(YnW addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yjx addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Ybpp _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn9 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ycvd en s base(YN _ _(proj1 M)_ _ Root)Hp HiBase At)as(out&Out&Fresh&Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbqH start s YMO M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybnf entry t YcZ YcY out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YzR,YiR,Yok;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QaYn.
Module QaYo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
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
Import QaM Qar Qwt QG Qah Qaw Qlc Qaq.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq QY Qae Qad.
Import alignment.
Import panLang.
Import Qzx QiB QaQ.
Import list.
Import extra.
Import QZJ QbK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qaq QiB Qae QG QY QQ QU Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad QHL QCr Qai QAl QgV Qzx QHS QbK QZJ QaH Qah Qar Qae Qaw.
Import SourceSemantics.
Import QZJ QbK Qar QY Qaq.
Import Qc7 QaYm QdC Qcc QgV.
Theorem Ycvg {F}(start wrapper s:state 64 F)base p args b ls rt:code start=Yi ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper p s ->YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst/\ w2n base<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YJK p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(Ycve wrapper s base(YN _ _ C _ _ Wrapper)Hp Fit Within)as(dst&A&Low&End).
cbn[YJ]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
Theorem Ycvh {F}(start wrapper s:state 64 F)base lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start after_block_read wrapper ->Yn wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper Yw0 s ->lower<=clock s ->exists hp fp sp,YaH s hp fp sp/\ YbD hp fp sp/\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:YZ s).
{ refine(Yld YJK start s Yw0 lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yqf YJK after_block_read wrapper s Yw0(w2n base)decoder_call_allocations(YN _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h&H&L&_).
destruct A as(hp&fp&sp&V&O);destruct V as(Ptr&Fp&Sp).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem Ycvi input ctxt s0 k(en last:state 64 _)base a lower result site args initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YJ site(strlit "decode_account_from_leaf")args ->YcR after_block_read en(YnW a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(Ycvg start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out&Out&Low&End).
assert(Mat:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(Yxt _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Ycvh start en u base lower M(Yaa _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h&fp&sc&Ptr&Ord&Floor).
assert(Cell:memory t a=memory u a).
{ refine(YcvY start u t Yw0 args b ls rt r a out M(Yaa _ _ _ D)All Here Enter(YXh input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold YnW in*;rewrite Cell;exact Prior.
Qed.
End QaYo.
Module QmA.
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
Import Qa6 Qbd QbW QbG Qg8 QaA Qak QQ QY QaW Qdi QgW QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdf QaW QfE QbW QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QUH Qc1 QkH Qjp.
Theorem Ycvj input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->YcuQ st YaF 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkM _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yev<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbP _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkD _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YcuS start _ _ _ M(Yaa _ _ _ D)E Run).
Qed.
Theorem Ycvk input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->YcuQ u YaF 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End QmA.
Module Qh9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qan QG Qah Qaw Qlc Qaq.
Import QN QJ QcI Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import Qan Qig.
Import panLang.
Import QaCs QiB QbX QaEo.
Import SourceSemantics.
Import Qdc QaH Qc1 Qyy Qac Qai.
Import Qc7 QhW QfM QaYn QaYo Qag.
Lemma Ycvl {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YJ p(strlit "key_to_nibbles")args ->args=YbpJ.
Proof.
intros C At Here;pose proof(YaR YbpK YpK(proj1 dispatch_key_arguments)after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YbpK]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YRY)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Ycvm {F}(en s:state 64 F)site args b ls rt buf addr:code en=Yi ->reached after_block_read en site s ->YJ site(strlit "key_to_nibbles")args ->QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaF=Some(ValWord buf) ->w2n buf+64<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs&A&L&Tick)Buf Floor;pose proof(Ycvl en s site args C At Here)as ->.
change(FLOOKUP(globals s)YRY=Some(ValWord buf))in Buf.
cbn[YbpJ extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YbpI _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qag.entry_ok YaF Yr6)(functions guestAst)=true/\keeps_key YaF Yr6 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YcvJ en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YcvG in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+exact(Ycvf start en base a p args(memory en a)M(Yaa _ _ _ D)Root Hp Limit Room Sponge Here).
+exact(Ycvi input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yaf YaF Yr6(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(Ycvm en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem Ycvn input ctxt s0 k en last base nib owner tab stop lower result:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Yt6 en owner tab stop ->Yn en base ->w2n base<=w2n Yy ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->w2n YG<=w2n owner ->w2n YG<=w2n tab ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Yt6 last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YcvK en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;destruct Where as[->|(off&B& ->)];rewrite Yq by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qh9.
Module QaYp.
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
Import Qa6 Qbd QQ QY QaW QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdf QaW QfE QA3 QtV QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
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
Import QaM Qwt QG Qah Qlc.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QY Qae Qad.
Import alignment.
Import QaW.
Import panLang.
Import QaCs QiB QbX.
Import SourceSemantics.
Import Qdc QaH QfE Qa6 Qc1 Qjp Qai.
Import Qc7 QhW Qag.
Local Opaque guestAst Yi.
Import QNn Q4E Q3H Qh9 Qcw Qdf Qy0 QmA QJh QtV QfE Qa6 QgW.
Theorem Ycvo input ctxt s0 k sys ptr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcSJ true start sys ptr C Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcSK true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe(eq_refl:YfA Yeg YKa YP4(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycv3 input ctxt s0 k st key D Visit Member)as(bs&p&B&P&Fit).
pose proof(YN _ _ C _ _ Visit)as Cs;destruct(YcuK key Member)as(Stable&_&Kept&_).
rewrite(proj2(Yaf _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as<-.
exists bs;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QUH Qc1 QkH Qjp.
Theorem Ycvp input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys p u ->YcuQ u YaF 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe(eq_refl:YfA Yeg YKa YP4(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem Ycvq input ctxt s0 k sys en t base bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->reached(Yh guestFn_process_checked_system_transaction)sys after_block_read en ->Yn en base ->w2n base<=w2n Yy ->YG1 en base bs tab ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yn t stop/\w2n base<=w2n stop<=w2n Yy/\YG1 t stop bs tab/\ FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Ce.
destruct(Ycvp input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YkW en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yie after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(Yctz t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Ycty en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yao _ _(proj1 Qdf.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yao _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaYp.
Module QaYq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC QU ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QQ QY QaW QgW QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import QfE QaW Qc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC QU ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QQ QY QaW QgW QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QaW QfE QvK QgW Qbd QnI.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QvZ QaYp QvW.
Theorem Ycvr {F}(start sys:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->exists buf base,Yn sys base/\w2n buf+64<=w2n base/\ forall p en,reached(Yh guestFn_process_checked_system_transaction)sys p en ->FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init(eq_refl:YfA Yeg YKa YP4(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ Reach)as Cs.
destruct(YcTr start st M B Reach)as(buf&Buf&Floor).
assert(At:reached Yev st Qc4.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yqf fresh_tx_site Yev st sys Qc4.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base&Ptr&Older&Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yaf _ _ Table _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem Ycvs input ctxt s0 k sys key owner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")key ->Yn sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:YfA Yeg YKa YP4(Yh guestFn_process_checked_system_transaction)=false)Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YDq input ctxt s0 k st D Visit)as(buf&Key&bs&tab&Bs&_&_&Gap&Fit&_).
destruct(Ycvo input ctxt s0 k sys key D Root Target)as(b&B&Older).
destruct(Ycvr start sys M(Yaa _ _ _ D)Root)as(h&base&H&Low&Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Safe&Keeps&_).
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as<-.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia.
Qed.
End QaYq.
Module QaYr.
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
Import QG QN QT QJ QQ Qac Qad Qae QeZ QaT Qa0 Qc4 QaNH QaL Qq9 QeO Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qei QhU QaX QEv Qag Qy4 Qai QaYZ.
Import Q6s QyI QjP.
Lemma Ycvt {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yan after owner 8 src/\YJV after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YCS after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPJ start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QyI.YcbG mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcRs _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcQg mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
Lemma Ycvu {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YPJ start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QyI.YcbG mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma Ycvv {F}(start sys mid mark after:state 64 F)target owner:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.
pose proof Root as At.
destruct(YPJ start sys mid M B At New)as(base&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
rewrite Tx in Ts;injection Ts as<-.
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Endian&_).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yao(strlit "bs")setter_member(proj1(YcRv _(or_intror eq_refl))) (Yep 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(Ycud mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem Ycvw {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yep 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->Yn sys owner/\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(Ys3 start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycvu start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
split;[exact Ptr|intro Floor].
pose proof(Ycvv start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yj mark)(Yj after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(Ycuo sys mid second base FreshKeep F1)).
destruct(Ycvt start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
apply(Ycuo sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(Yao(strlit "bs")setter_member(proj1(YcRv _(or_intror eq_refl))) (Yep 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
apply(Ycue second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yan(Yj second)base 8 src);rewrite Frame;exact Slot|change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QaYr.
Module QaYs.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc4 QaL Qbj Qq9 Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU Qeg Qaf QY QaRU Qc7 QaX Qxu Qai QBM QfM Qkd QNn Qah Qaw QT0 QaNy QaYe.
Import SourceSemantics.
Local Opaque guestAst.
Import QjP QaYq QaYc QaYr QaNd.
Theorem Ycvx input ctxt s0 k sys wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcSC(Yh guestFn_process_checked_system_transaction)sys YT9 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\ reached(Yh guestFn_process_checked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_checked_system_transaction)sys YL1 ready/\follows_route Y7b YL1 ready YT9 wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yt6 st owner ct ce/\YTy st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Yt6 fin owner ct ce ->Yt6 lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YG1 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YG1 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YTy fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YTy lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Ycv1 start sys wrapper(proj1 M)AtSys Route)as(mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ycvt start sys mid mark after target M B FreshAt New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yj mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YN _ _(proj1 M)_ _ Root). }
destruct(Ycuf _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yj second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YPO _ _ _ _ _ Path).
destruct(Ycvw start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YCS done_ owner ct ce cr).
{ apply(YcbF second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold YlI;lia|cbv[cr record_offset];lia|change(Yan(Yj second)owner 8 src);rewrite Frame;exact Slot|change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live|change(YCS(Yj second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcQa start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycvu start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(Ycvs input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yan second base 8 src)by(change(Yan(Yj second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YJV second h src 20 24).
{ change(YJV(Yj second)h src 20 24);rewrite Frame;change(YJV after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Ycv6 second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YJV second frontier src 20 24)by(change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcUL second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YDr _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydh second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yj result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yj fin) /\be lookup=be(Yj fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yj fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yj ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Yt6(Yj result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yj result)f);rewrite FinalFrame;exact Hf.
++change(YG1(Yj result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yj result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YTy result base src cur ct ce)by(change(YTy(Yj result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(Ycv2 result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End QaYs.
Module QaYt.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qnb.
Lemma Ycvy {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop): (forall b n,small b n ->old b n) ->YzY s hp bs tab old ->YzY s hp bs tab small.
Proof.
intros Sub(B&Slot&Low&Gap&Fit&Apart&Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep)|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaYt.
Module QaYu.
Import alist.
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
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaNd.
Definition Ycvz:=match YL1 with Seq p _=>p|_=>Skip end.
Definition Ycw0:=match YL1 with Seq _ p=>p|_=>Skip end.
Definition YOD:=match Ycw0 with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YT9=YOD.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycw1 {F}(s t:state 64 F):evaluate(Ycvz,s)=(None,t) ->t=s.
Proof.
change Ycvz with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_&&_)%bool|];discriminate|congruence].
Qed.
End QaYu.
Module QlG.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QgW QaX.
Import SourceSemantics.
Import QaT Qbs.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK.
Definition YpM:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition YtN:=match Yhd with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Lemma YZv {F}(s sys:state 64 F)p q:Seq p q<>sysbody ->excludes_site YKa YY7 p=true ->mapped s ->reached(Seq p q)s sysbody sys ->exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys/\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[congruence|].
inversion E;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End QlG.
Module QaYv.
Import alist.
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
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QbY QaP.
Lemma Ycw2 {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(YdC,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QaYv.
Module Qp1.
Import alist.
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
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYW.
Import QlG QaYv QbY QaX.
Definition Yh8:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition Yuh:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YDJ:=match Yfs with Seq p _=>p|_=>Skip end.
Definition YuT:=match Yfs with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq Yuh YuT.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,reached QG.entry_call start Yh8 s ->evaluate(Yh8,s)=(None,t) ->lower<=clock t ->YcuZ s ->YcuZ t.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
End Qp1.
Module QaYw.
Import alist.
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
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Definition request_loop:=match Qda.declaration_named(strlit "i")Yg5 with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.
Hypothesis M:mapped start.
End RequestPath.
End QaYw.
Module QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaX QG.
Import SourceSemantics.
Import QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qam Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaYF QhY QiW Qi5 QaO QaK Qaa QdV QZ QaL QaYw.
Definition YpS {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit/\YaJ limit(globals s) /\ forall off v,List.In(off,v)fields ->off+8<=88/\Yan s bo off v.
Lemma Ycw3 {F}(s t:state 64 F)bo limit fields:globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->YpS s bo limit fields ->YpS t bo limit fields.
Proof.
intros G W D(B&Gap&Floor&Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[now rewrite D|unfold Yl;rewrite W;exact Val]].
Qed.
Lemma Ycw4 {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:mapped s ->YpS s bo limit fields ->QJ.entry_call s(YPt k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YpS t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Ent Run.
destruct(Yctb k s t args pc ls sh ret limit(Yctc limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New&W).
split;[rewrite(Yctd k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz&Dom&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yl;rewrite W;[exact Val|destruct Floor as(h&Ptr&Lo&Hi);rewrite Yq by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma Ycw5 {F}(s t:state 64 F)bo limit fields off e v:YpS s bo limit fields ->eval s e=Some(ValWord v) ->off<88 -> (forall k x,List.In(k,x)fields ->k<>off) ->evaluate(Store(YfP(strlit "bo")off)e,s)=(None,t) ->YpS t bo limit fields/\Yan t bo off v.
Proof.
intros(Bo&Gap&Floor&Fields)V Bound Away Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(YbT _ _ _ _ _ _(YdQ _ _ _ _ Bo)V Run)as(Dom&At&W).
destruct(Ybr _ _ _ _ Run)as(_&G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yl;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma Ycw6 {F}(s t:state 64 F)bo limit fields off e:mapped s ->YpS s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->evaluate(Store(YfP(strlit "bo")off)e,s)=(None,t) ->YpS t bo limit fields.
Proof.
intros M(Bo&Gap&Floor&Fields)Bound Above Run;pose proof Floor as(h&Ptr&Lo&Hi).
destruct(Ybr _ _ _ _ Run)as(_&G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz&Dk&Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yl;rewrite(YtE s t(YfP(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(YdQ _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yq by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End QeP.
Module QiE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QY QgW QbN QaX QG.
Import SourceSemantics.
Import Qac QaT QaL Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qam Qbs Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaYF Qb9 QiW Qbg Qam QbX QeP Qi5 QlG Qac.
Lemma Ycw7 {F} k key args q(s sys:state 64 F):mapped s ->YY7(YPt k)=true ->let p:=DecCall key One(YPt k)args q in reached p s sysbody sys ->exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in QJ.entry_call s(YPt k)args pc ls sh/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\ reached p s q mid/\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in*;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(YfE _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One|- _=>destruct(YfI v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition Ycw8 key off(q:prog 64):=Seq(Store(YfP(strlit "bo")off)(Var Local key))q.
Lemma Ycw9 {F}k key args off q(s sys:state 64 F)bo limit fields:mapped s ->YY7(YPt k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YpS s bo limit fields ->let body:=DecCall key One(YPt k)args(Ycw8 key off q)in reached body s sysbody sys ->exists mid value,reached body s q mid/\reached q mid sysbody sys/\YpS mid bo limit fields/\Yan mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(Ycw7 k key args(Ycw8 key off q)s sys M Allow R)as(pc&ls&sh&value&fin&Ent&Call&At&Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:YpS st bo limit fields)by(exact(Ycw4 k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(YZv st sys(Store(YfP(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid&StoreRun&Next&Visit).
destruct(Ycw5 st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaS)Bound Apart StoreRun)as(Kept&Slot).
exists mid,value;split;[eapply reached_trans;[exact At|exact Visit]|auto].
Qed.
Definition YcwA:=match Ytm with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma YcwB {F}(s sys:state 64 F)bo:mapped s ->YpS s bo(w2n bo+88)[(64,n2w 0)] ->reached Ytm s sysbody sys ->exists q,reached Ytm s YcwA q/\reached YcwA q sysbody sys/\YpS q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(Ycw9 BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a&_&A&Ar&La&_).
destruct(Ycw9 BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b&_&B&Br&Lb&_).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(Ycw9 BlockList(strlit "logs")_ 40 YcwA b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c&_&C&Cr&Lc&_).
exists c;split;[eapply reached_trans;[exact AB|exact C]|auto].
Qed.
End QiE.
Module QjQ.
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
Import Qam QQ QY QgW QaX Qad.
Import SourceSemantics.
Import Qac QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qax Qam Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaYF QiW Qi5 QlG Qac QiE Qb8 QeP QaT Qam Qad Qbg.
Definition req_args:list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition YcwC:=match YcwA with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma YcwD {F}(s sys:state 64 F)bo:mapped s ->YpS s bo(w2n bo+88)[(64,n2w 0)] ->reached YcwA s sysbody sys ->exists u arr,reached YcwA s YcwC u/\reached YcwC u sysbody sys/\ w2n bo+88<=w2n arr/\YpS u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(Ycw7 BlockAllocate(strlit "reqs")req_args(Ycw8(strlit "reqs")56 YcwC)s sys M eq_refl R)as(pc&ls&sh&value&fin&Ent&Run&At&Rest).
pose proof(Ycw4 BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs&Args&Look&NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YPt BlockAllocate)with(strlit "alloc")in Look;rewrite Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
assert(End:w2n bo+88<=w2n value/\w2n value<=w2n Yy).
{ destruct L as(_&_& (base&Ptr&Bound) &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as<-;exact Bound. }
set(next:=Yac value(n2w 128))in*;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in*.
assert(Ls:YpS st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B&_&_&Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(YZv st sys(Store(YfP(strlit "bo")56)(Var Local(strlit "reqs")))YcwC ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u&Write&Next&Visit).
destruct(Ycw5 st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaS)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo&Bound&Floor&Fields) &New).
exists u,value;split;[eapply reached_trans;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as<- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma YcwE {F}(s sys:state 64 F)bo arr:mapped s ->YpS s bo(w2n arr+128)(req_fields arr) ->reached YcwC s sysbody sys ->exists t,reached YcwC s YwC t/\reached YwC t sysbody sys/\YpS t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")))YwC).
destruct(Ycw9 BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u&_&A&Rest&Lu&_).
destruct(YZv u sys(Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")))YwC ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t&StoreRun&Next&Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(Ycw6 u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End QjQ.
Module Qi2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QbY Qi5 QhI QaB Qb9.
Definition YcwF f:=negb(existsb(fun n=>bool_decide(f=strlit n)) ["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaD(Ylo "bal_init")YcwF)(functions guestAst)=true/\ checked_spine(Ylo "bal_init")YcwF Ytm=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcwG {F}(s a b:state 64 F):code s=Yi ->reached Ytm s YwC a ->reached Ytm s YwC b ->a=b.
Proof. intros C A B;exact(YcdA _ _(proj1 builder_spine_checked)Ytm s a b YwC(proj2 builder_spine_checked)C eq_refl A B). Qed.
End Qi2.
Module QjT.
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
Import QaA Qak QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX Qfn Qi5 QfS Qi7 QbY Qar QCl Quj Qb8 QeP.
Lemma YcwH {F}(s t:state 64 F)bo limit fields:mapped s ->YZ s ->YpS s bo limit fields ->evaluate(YPr,s)=(None,t) ->YpS t bo limit fields.
Proof.
intros M(hp&fp&sp&P&O) (Bo&Low& (floor&Ptr&End&Hi) &Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yctt en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&Al&Lo&_&Space&_&_&Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yao _ YVF _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz&Dom&Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QjT.
Module QaYx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaHm QaJG QaLO QaIa.
Import lemmas.
Lemma YcwI {F}(s t:state 64 F)pl payload off n out:Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->evaluate(YbzJ,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(Yc4 _ _ _ _ _ _ Run)as(u&Write&Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbT s u _ _ _ _(Ybj _ _ _ _ P)V Write)as(_&Word&_).
pose proof(proj1(Ybr _ _ _ _ Write))as L.
assert(Keep:Yc3s 56(match YbzJ with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply Yc3x;[lia|first[apply Yc3v|apply Yc3w]|]|apply Yc3t]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_&_&Frame);rewrite Frame;[exact Word|left;rewrite Yq by lia;lia].
Qed.
Theorem YcwJ {F}(s t:state 64 F)pl payload len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->evaluate(Yc9w,s)=(Some(panSem.Return out),t) ->exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows/\memory t(pl+n2w 56)%w=panSem.Word count/\ w2n payload<=w2n rows/\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(YcJR s t pl len bal wd out C P L B W Fit Run)as(_&_&Cnt&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Next& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as<-.
rewrite C in Look;destruct(YcJQ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yc7A st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yat;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(YcwI b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaS)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End QaYx.
Module QaYy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJG QaJF.
Import lemmas.
Import QaGc QJ Qae Qad QQ QaYx.
Definition YcwK(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\w2n base<=w2n rows/\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem YcwL {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YbzM,s)=(Some(panSem.Return out),t) ->YcwK(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(Yc9v s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Yc9x b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
unfold YcwK;rewrite<-Mem;apply(YcwJ u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
Qed.
End QaYy.
Module QaYz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qax QaM QgI QaO Qbg Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 QJ QaJI QaB QQ QaLM Qae Qad Q13 QG.
Import lemmas.
Import QaLR QaLS QaLT QaYy.
Lemma YcwM {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start YcA5 s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YcA5,s)=(Some(panSem.Return out),t) ->YcwK(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaG YcJW _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YPV s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(Yc4 _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybr _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybr _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(YcwL z t pl hp base lo wd bal len out(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition YcwN keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->YcJY s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YcwK(memory t)pl base len.
Lemma YcwO:YcwN YcA3 YcA4.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YcJZ s YcA3 Vars)as Ready.
destruct(YcJM start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(YcwM start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);apply T,Ready;cbn;auto.
Qed.
Lemma YcwP keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->YcwN(key::keys)p ->YcwN keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yyk _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcJY b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem YcwQ:YcwN[]YcJd.
Proof.
do 4(apply YcwP;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(YcwO F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[YcA3 List.In]in*;tauto.
Qed.
Import QaLR QaLS Qer.
Lemma YcwR a e p:YcwN[]p ->YcwN[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma YcwS:YcwN[]YcJj.
Proof. apply YcwR,YcwR,YcwQ. Qed.
Theorem YcwT {F}(start s t:state 64 F)hp scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcJg s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->evaluate(YcJg,s)=(Some(panSem.Return out),t) ->YcwK(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaG YcJh YcJi _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YPV s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcJi s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(YaoZ _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yac hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcJj b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(YcwS F start b last top scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End QaYz.
Module QaZ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM QgI QaO Qda QaK Qbg Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLT QaLU QaGj QLW Qac Qa4 ProtectedGlobal.
Import GasLimit.
Import QaLV QaH3 Qgr QaYz QaYy.
Theorem YcwU {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->YcwK(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJo _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y4X pl)+32=w2n pl)by(apply YcJn;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(YcwT start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YcJl start entry z pl(Y4X pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybj inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybr _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)YcJg eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybzf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yq;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(Yc0q F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows&count&X&Y&Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows/\memory last(pl+n2w 56)%w=panSem.Word count/\w2n raw<=w2n rows/\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QaZ0.
Module QaZ1.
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
Import QN QT QU Qaa QaM Qda Qbg QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QaHM Qac Qad Qae QaGk Qaa Qgr QtK.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qah QjN QUd Qad QaJL QaW6 QaGj QaM QcA QaGl QgI QaHM Qac.
Local Opaque guestAst evaluate_decls.
Import QaZ0.
Definition YcwV(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,mem(pl+n2w 48)%w=panSem.Word rows/\mem(pl+n2w 56)%w=panSem.Word count/\ sourceBase<=w2n rows/\w2n rows+44*w2n count<=w2n pl.
Theorem YcwW input start final base scratch:mapped start ->YcAB input start final base scratch ->sourceBase<=w2n base<=w2n Yy ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in YcwV(memory final)(Yac si(n2w 96)).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yac si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc1r _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yyk _ _ _ _ V0)as(lo& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yyk _ _ _ _ V1)as(vh& ->).
destruct(Yc1r _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yyk _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YclJ start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yhh _ _ _ _ Ybzn _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybzm b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybzd=Some[ValWord raw;ValWord n]).
{ cbn[Ybzd extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(YcwU start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows&count&Ptr&Num&Low&End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yy)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QaUy Qaw.
Theorem YcwX input ctxt s0 k s t base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->Yn s base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in YcwV(memory t)(Yac si(n2w 96)).
Proof.
intros D At Run H;destruct(Yc22 input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yn in H,Hb;rewrite H in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YchS(set_clock k s0)s M(Yaa _ _ _ D)At)as(hp&fp&sp& (Hp&_) &Low&High&_).
rewrite H in Hp;injection Hp as<-.
exact(YcwW input(set_clock k s0)t base scratch M(proj2(YcAC input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaZ1.
Module Qgn.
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
Import QaM QgI Qac QaB Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw QaI9 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaV0 QcB Qan Qar QaV5 QkH Qag QaB QaVR QaVL QaVS QaVT Qbd Qd4 QaHQ QaZ1.
Lemma YcwY m1 m2 pl:YcwV m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->YcwV m2 pl.
Proof. intros(rows&count&Ptr&Num&Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QaVw Qmf.
Definition Yis {F}(start:state 64 F)(si:word 64) :=forall ws,Yn(YcC start)ws ->w2n ws+640<=w2n si.
Theorem YcwZ input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->Yeg p=true ->exists si pl fin key b,Yis start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwV(memory b)pl/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yciv c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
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
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YcjB _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(YclC start d Yf4 M Base(YHD _ _ D)eq_refl At)as(w&Hd&_&lim&Hlim&Fits).
unfold Yn in Hw,Hd;rewrite Hw in Hd;injection Hd as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwX input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwY(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
End Qgn.
Module QaZ2.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QdC Qnj.
Import Qha QgV Qkl Qkb Qab QaS.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qag Qfn Qy7 Qdq QHZ Qbm QIi QIj QIt QfX QaM QcB.
Import Qdf Qfq Qa6 Qac QaS Qdn QA3 QBy Qak QaA QaWH Qhz QdC Qfm QHR QaWL Qg8.
Example state_init_checks_floor:YFd(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycwa {F}(s t:state 64 F)low rv:mapped s ->YaJ low(globals s) ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return rv),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhh _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(Yqf YKl root s u YRl low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs&H&Before&Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaG(Ymm(strlit "bs")80)YB7 u last rv eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytu u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YsJ _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YB7,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem Ycwb {F}(s u:state 64 F)high:mapped s ->YaJ high(globals s) ->reached YcRM s Yev u ->exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(Ycll(panLang.Call(Some(None,None))(strlit "state_init")YFS)YcRr s Yev u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Yclw z u(proj1(YI _ _ _ _ Init M))Rest)as<-.
destruct(YbP _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ycwa(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QaZ2.
Module QaZ3.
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
Import QN QT QU Qaa QaM QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qah Qbs QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVL QaVS Qbd QaW1 QaW0 QaWJ QaWK QaWL Qa6 QaNS QaZ1 Qgn QaZ2.
Theorem Ycwc input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl(fin bs:word 64),Yis start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\YcwV(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YcwZ input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycwb z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YcwY(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
End QaZ3.
Module QaZ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qbd QY QaW QgW QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qg1 QaW Qbd QfE QhI Qii QfN Qan QaXJ QaVL QaXL QgP Qgn Qd4 QaZ1 QaZ3.
Theorem Ycwd input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->exists h hdr si pl key bs arr n,Yis start si/\reached QG.entry_call start Yy7 h/\ reached Yy7 h(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn h hdr/\w2n hdr<=w2n Yy/\YcO h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\ w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YcwV(memory h)pl/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\ (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoT h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcU8 input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycwc input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(Ycoq st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(YqT st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yn in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycom st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QaZ4.
Module QaZ5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA Quz QFS QaL3 QaOn QaOm Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOx QaOl QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QfN QaOw QaOm QaP1 QaTl Qgh QaTw QaUq.
Definition Ycwe(first second:word 64) :DescriptorPairCheck:= {|accept_pair:=fun _ p n=>p=first/\ n=second|}.
Definition YMv {F}(s:state 64 F)(slot first second:word 64):=memory s slot=Word first/\memory s(slot+n2w 8)%w=Word second.
Lemma Ycwf {F}(s:state 64 F)slot h first second:YMv s slot first second<-> @Yhv(Ycwe first second)F s slot h 1.
Proof.
split.
- intros(P&N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first/\memory s(slot+n2w 8)%w=Word second/\first=first/\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p&n&P&N& -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma Ycwg {F}(row st:state 64 F)key i slot first second:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YMv row slot first second ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->YMv st slot first second.
Proof.
intros C Ix Key Low Room(P&N) (b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")key)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia)Run)as(width&Limit&_&G&Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yq by lia;lia);exact N.
Qed.
Theorem Ycwh input ctxt s0 k hdr lower row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhA row ->YcX3 row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->YoT row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YMv row slot first second ->evaluate(YhA,row)=(None,t) ->lower<=clock t ->YMv t slot first second.
Proof.
intros D start Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcWj input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcX1 input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YMv st slot first second)by(apply(Ycwg row st key(n2w i)slot first second(YN _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
pose proof(tracked_positive_descriptor_setter(pair_check:=Ycwe first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good(proj1(Ycwf st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_&After).
exact(proj2(Ycwf mid slot h first second)After).
Qed.
End QaZ5.
Module QaZ6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QLW Qak Qae QgV QiR QaSs QaSO.
Definition after_request_encoding:=match YMQ with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem Ycwi {F}(s t:state 64 F) (hdr:word 64)ret:mapped s ->YaJ(w2n hdr)(globals s) ->evaluate(YMQ,s)=(Some(panSem.Return ret),t) ->exists base top n u last,reached YMQ s after_request_encoding u/\ evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5/\ FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\ Yn u top/\w2n hdr<=w2n base/\w2n base+80<=w2n top<=w2n Yy/\Ycdd u base n(w2n top) /\ (forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ (forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base&Hp&Low&Limit)E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycf9 en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a B;apply Older;lia.
Qed.
End QaZ6.
Module QaZ7.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIw.
Import Parameters.
Import QaTL QaTh QaTg QaSz QcB QRE ProtectedGlobal Qac Qar QJ.
Import QaTj QaOb.
Definition Ycwj {F}(s t:state 64 F) (hdr:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem Ycwk {F}(s t:state 64 F)h hp hdr live kinds node ret:mapped s ->YZ s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->w2n hdr<=w2n h ->Yb5 s YcZ YcY YG ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(Ycfj s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)as(fr&head&post&next&At&Loop&Stack&Frames&Grow&PH&DH&AH&Older&Exit).
pose proof(Ycg6 head post h next hdr fr[fr]live kinds(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(Ycg4 s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_&_&_&_&_&_&Room&_);lia.
Qed.
Theorem Ycwl {F}root(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start(Yh guestFn_node_rlp)s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Low(Runtime&Arena)At Pool Typed In Nd E.
destruct(YcWR root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
pose proof Pool as(_&_&_&Hp&_);destruct(Runtime s hp At Hp)as(Cap&Lay).
destruct Arms as[(Mem&Gl&Dom)|(en&z&rv&Ent&N&Same&Miss&Run&Mem&Gl&Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:Ycwj en z hdr).
{ apply(Ycwk en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End QaZ7.
Module QaZ8.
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
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QC4 QDf Qan Qdd QaY Qad QaIw.
Import list.
Import QaSa Qae QaA.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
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
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QC4 QDf Qan Qdd QaY Qad QaIw.
Import QcB QVE QaM ProtectedGlobal QTP QaA.
Definition header_keccak_args:list(exp 64):=[YjY(strlit "pl")64;YjY(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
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
Import QN QT QU QaB QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QC4 QDf Qan Qdd QaY Qad QaIw QaSt QcB Qae QaZ7 QaXQ QaSb.
Theorem Ycwm {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YMC s YSj YUX ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycdd s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\Ycwj s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by lia.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycei entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem Ycwn {F}(s t:state 64 F)hdr dst ret:mapped s ->Yb5 s YcZ YcY YG ->Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Low Fit E.
destruct(YaG(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YjY(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbP _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YjY(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YjY(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(YgT s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(Ybnh s u(YjY(strlit "pl")64)(YjY(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem Ycwo {F}(s t:state 64 F)base hp n rh bh hdr ret:mapped s ->YMC s YSj YUX ->Yb5 s YcZ YcY YG ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->Ycdd s base n(w2n hp) ->w2n YG<=w2n hdr ->evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaG(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u&Hash&End).
destruct(Ycwm s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G&Tu).
pose proof(Yil _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:Yb5 u YcZ YcY YG)by(unfold Yb5;rewrite G;exact Layout).
pose proof(Ycwn u t hdr bh ret(YI _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End QaZ8.
Module QaZ9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QY Quz QaL3.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0 QaP1 QaPS Qai.
Import Qii Qaw Qah QaM QaTl QfN QaS8 QAr QcQ QaZ5 QaU0 QaUq.
Theorem Ycwp input ctxt s0 k head t hdr mark lower arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YtR head ->YcX3 head hdr mark ->indexed_root_fields head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->YoT head arr mark n ->n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->YyM start hdr arr) ->w2n hdr<=w2n mark ->YMv head slot first second ->w2n slot+16<=w2n mark ->YyM start hdr slot ->evaluate(YtR,head)=(None,t) ->lower<=clock t ->YMv t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ycd1 start mark hdr lower M(Yaa _ _ _ D)Low Prior Saved)as Writes.
pose proof(descriptor_rows_via_setter input ctxt s0 k hdr lower D(positive_descriptor_setter start lower M(Yaa _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached YtR head YtR s ->YcX3 s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoT s arr mark n ->YMv s slot first second ->evaluate(YtR,s)=(None,t) ->YMv t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YcfC input ctxt s0 k(dec_clock s)hdr arr D M(Yaa _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct(YcfC input ctxt s0 k(dec_clock s)hdr arr D M(Yaa _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key&K&Safe).
destruct(YcfC input ctxt s0 k(dec_clock s)hdr slot D M(Yaa _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' &K' &Safe');rewrite K in K';injection K' as<-.
pose proof(Ycwh input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph&Tab&Hm);pose proof(YcXj input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybg(strlit "slice_arr")YhA eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybg(strlit "n")YhA eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
Qed.
End QaZ9.
Module QaZA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qam.
Import lemmas.
Import QoR.
Import Parameters.
Import Qan QcB QaQ Qaa QoR QaK QgM.
Import QaX QAT QaO Qax QcN Qan Qam QQ QbX QaY Qgh QaT.
Import SourceSemantics.
Import Qgh QaB.
Local Opaque guestAst Yi evaluate.
Import QaOX QRE QAr.
Import QVE QaM ProtectedGlobal QaY QaK.
Definition publish_root_digest:=match YcWL with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Import Qbt Qae Qax QaOY QaO QaOa QLW Qpy QZH.
Import QaSz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Definition allocate_root_digest:=match YcWL with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import QaZ7 QaTj.
Theorem Ycwq {F}(s t:state 64 F)hdr node dst len ret:code s=Yi ->Yb5 s YcZ YcY YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yil _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbT u v _(Var Local(strlit "h"))_ dst(Ybj u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybr _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(YmR v t _ _ _ Dv Done)as[-> ->].
intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(Ybnh s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem Ycwr {F}(s t:state 64 F)hdr node hp ptr len ret:code s=Yi ->Yb5 s YcZ YcY YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair Low Base E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(Yd8(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb5 en YcZ YcY YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord YcZ));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord YcY));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ycwq en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.
Theorem Ycws {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start YcWL s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->YcO s hdr ->evaluate(YcWL,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycwl root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(Ycg9 root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr&len&next& -> &Hp&Base&Cap&Scratch&Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(Ycwr after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
End QaZA.
Module QaZB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR Qan QaQ Qfe QKX.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QcN Qan QQ QbX Qgh QaT.
Import SourceSemantics.
Import Qfe QKX Qgh QaB.
Local Opaque guestAst Yi evaluate.
Import QaON QRE QB3 Qdi QpL QaA QaOd Qak.
Import QLW QaTj QaOX QaSz QaZA QaZ7 QaTk.
Theorem Ycwt {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start(Yh guestFn_node_hash)s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "node")node ->YcO s hdr ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycwj s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(YxK s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcWL en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycwj en last hdr);apply(Ycws root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Definition Ycwu {F}(s t:state 64 F)(hdr dst:word 64):=forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr -> (w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem Ycwv {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycg8 root start ->reached root start nonempty_root_hash s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycwj en z hdr).
{ exact(Ycwt root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaG copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(YmR u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qfe.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem Ycww {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycg8 origin start ->reached origin start(Yh guestFn_mpt_root)s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit T E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcGL s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Ynk _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(Ycwv origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.
Theorem Ycwx {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycg8 origin start ->reached origin start index_root_tail s ->typed_root_handle s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->YcO s hdr ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->Ycwu s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(YaG(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbP _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkD _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(Ycww origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaG(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVx(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(YmR released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QaZB.
Module QaZC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR Qan QaQ Qwp Qaa QaS.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QY Qwp QaS QaL1 QaL3 QcN Qan QQ QbX Qaw Qgh QaT Qah Qac.
Import SourceSemantics.
Import Qgh.
Local Opaque guestAst Yi evaluate.
Import QB3 QAr Qpy QZH QaOd QaL3 QLW Qak QaS8 QaP1 QWU QaL1 Qae Qwp Qex.
Import QaTl Qai QgV QaZ5 QaZ9 QaZB QaTm Qis Qii QaTv QaUr.
Theorem Ycwy input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7Q s initial arr n ->(0<n ->YyM start hdr arr) ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n initial ->YMv s slot first second ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->Ya s(strlit "out")dst -> (w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YMv t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcIY start u M B(reached_trans _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcO u hdr).
{ apply(YqT s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YtR index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YtR,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfU YtR eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcX3 head hdr mark).
{ split;[exact(YcKc u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s YtR head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(Ycd2 input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi&Arr0&N0&Bound&Size&V0).
unfold Yn in Hi;rewrite Hp in Hi;injection Hi as<-.
assert(Call:Y7Q s mark arr n)by(unfold Y7Q;auto 8).
destruct(YcgX s head mark arr n Call Keys Old)as(Ah&Nh&Vh).
assert(Phead:YMv head slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia. }
pose proof(Ycwp input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv(empty_index_root_fields head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:YcO post mark)by(apply(YqT post post hdr mark Tpost Low);auto).
assert(EndFrame:Ycwu post final mark dst).
{ apply(Ycwx index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (YcgG start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybg(strlit "out")YtR eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybg(strlit "mark")YtR eq_refl head post None Loop Logic.I);exact Mark. }
change(YMv final slot first second);destruct Ppost as(P1&P2);split;rewrite EndFrame;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem Ycwz input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7Q s initial arr n ->(0<n ->YyM start hdr arr) ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YMv s slot first second ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YMv t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark&Hp&Low&Cap).
destruct Call as(Initial&Rest);unfold Yn in Initial,Hp;rewrite Hp in Initial;injection Initial as<-.
eapply(Ycwy input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QaZC.
Module QaZD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QcN Qan QQ QbX QaY QaT Qah.
Import SourceSemantics.
Import QTP QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH Qdi QaA Qai Qak Qae QaS9 QiG Qh7 QgV Qii QaTm Qis QfN QaZC QaZ5 QaUr.
Theorem Ycx0 input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaJ(w2n hdr)(globals pre) ->YcO pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->Yn pre mark ->eval pre(YjY(strlit "pl")32)=Some(ValWord arr) ->eval pre(YjY(strlit "pl")40)=Some(ValWord(n2w n)) -> (0<n ->YyM start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoT pre arr mark n ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YMv pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre Yyu b/\ evaluate(Yyu,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\locals b=locals pre/\YcO b hdr/\YMv b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaG(Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre Yyu b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yil _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Ycd4 pre b YcVY(w2n hdr)C Floor Call)|]]]].
split;[exact(Yil _ _ _ _ Call)|].
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y7Q entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(YcgH input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(Ycwz input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QaZD.
Module QaZE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ Qaa QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QY QaS QcN Qan QQ QbX QaT Qah Qac.
Import SourceSemantics.
Import QTP QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH Qdi QaA Qai Qak QaS9 Qh7 QgV QiR Qii Qis QaTs QaZ5 QaZC.
Theorem Ycx1 input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyu s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcO s hdr ->eval s(YjY(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YMv s slot first second ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yyu s YMQ u/\evaluate(YMQ,u)=(Some(panSem.Return ret),last) /\ YaJ(w2n hdr)(globals u) /\YMv u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcgY s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)as(base&top&b&last&Hit&Phase&Arr&Nn&Wb&Hp&Before&Range&Limit&Prefix&Old&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "build_mpt_indexed")args)YMQ b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached Yyu s YMQ u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yxt _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Ycd4 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y7Q entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(YcgW b base top n Prefix);[destruct Tab as(bs&tab&_&_&L&Lo&Hi&_);lia|exact Limit]. }
assert(Pb:YMv b slot first second).
{ destruct Pair as(P1&P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
eapply(Ycwz input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaZE.
Module QaZF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QcN Qan QQ QbX QaT Qah Qac.
Import SourceSemantics.
Import QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QaA Qai Qh7 QgV QiR QaSp Qii QaTm Qis.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y7Q entry mark arr n ->(0<n ->YyM start hdr arr) ->matched_builder_result entry hdr lower.
Import QaUt QaSp QaZE QaZ5 Qii.
Theorem Ycx2 input ctxt s0 k s t hdr wd ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyu s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->YcO s hdr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YyM start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YMv s slot first second ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last,reached Yyu s YMQ u/\evaluate(YMQ,u)=(Some(panSem.Return ret),last) /\ YaJ(w2n hdr)(globals u) /\YMv u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycf6 s t hdr wd ret Ms Floor W E)as(base&top&count&b&last&Hit&Phase&Read&Arr&Nn&Wb&Hp&Range&Limit&_).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "build_mpt_indexed")args)YMQ b last ret eq_refl Phase)as(u&Call&Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Args:Ya entry(strlit "slice_arr")base/\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(YchB entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(Ycx1 input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QaZF.
Module QaZG.
Import QaU Qai Qaa QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qaa QcN Qep Qac QhZ QiU QhI Qja QiJ Qjd Qi3 QiS Qje Qii Qis QfN Qhu QiG Qan QaZD QaZ5 QaM QU QaZF.
Theorem Ycx3 input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YMv en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YyM start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists pre b last,reached YgG en indexed_transactions pre/\reached indexed_transactions pre YMQ b/\evaluate(YMQ,b)=(Some(panSem.Return ret),last) /\ YaJ(w2n hdr)(globals b) /\YMv b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0&Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcV5 start en M(Yaa _ _ _ D)Site)as Layout.
destruct(YceS en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcV2 en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YceT p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(YcdC en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(YceR en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&B).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YcfB en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ycgb pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:YoT pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold Ynm in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YcgU hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaP _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YMv pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
destruct(Ycx0 input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(Ycx2 input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
exists pre,u,last';split;[exact To|split;[exact(reached_trans _ _ _ _ _ _ Path More)|auto]].
Qed.
End QaZG.
Module QaZH.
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
Import Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa QcN Qep Qac Qaj Qan QiJ Qai QaSt QaXN QaXO QaXP QaXS QhI QfX QaM Qii QfN QaZ5 QaZ6 QaZ8 QaZG.
Theorem Ycx4 input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcO en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YyM start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoT en arr hdr n ->YMv en slot first second ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YyM start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->YMv fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Ycx3 input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)as(pre&b&lastb&To&Hit&Phase&Fb&After).
pose proof(reached_trans _ _ _ _ _ _ To Hit)as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycwi b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)as(base&hp&m&u&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&_&Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ Hit HitU)as PU.
pose proof(Ycoz pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(Ycp7 true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(Ycp7 false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(Ycwo u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us) (Ycov start u M(Yaa _ _ _ D)Us)(Ycow start u M(Yaa _ _ _ D)Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YX0 Ycox YcdB Closed YgG Spine en u after_request_encoding(proj1 Me) (reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(YsJ _ _ _ _ _ Path _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yx in Data;injection Data as Mem G.
destruct After as(P&N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End QaZH.
Module QaZI.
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
Import Qa6 Qaj QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qg1 Qac Qaj QhI QaVL Qa6 Qdb Qaz QgT QaX QeT Qbl QcA.
Definition Ycx5:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition Ycx6(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:unique_route Ycx5 Ycx6 Yev Yy7/\ spine_check Ycx5 Ycx6 Ycx6 Yev=true/\ Qaj.YmY no_reads(before_mark Ycx6 Yev)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycx7 input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yn h hp/\ w2n(YE bs)+64<=w2n hp/\YsL h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct header_scan_checked as(U&Check&Read).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(Ycm9 input ctxt s0 k st D Origin)as(bs&hp&G&H&Bound&Layout).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(YgH _(@Yh3 _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact Bound|]]].
apply(Ycm8 st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaZI.
Module QaZJ.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdf QcN Qg1 Qhp Qep Qbs Qac Qak QeV QhI Qii Qan QaI Qi6 Qcw Qgn QaZ4 QaZH QaZ1 QaZI QgT Qaz.
Theorem Ycx8 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists h hdr ret fin si pl bs,Yis start si/\reached QG.entry_call start Yy7 h/\ let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in reached QG.entry_call start constructor_tail out/\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\ YaJ(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\YcO out hdr/\memory out si=Word pl/\YcwV(memory out)pl/\w2n(YE bs)+64<=w2n hdr/\YsL out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycwd input ctxt s0 k sys D Root)as(h&hp&si&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
destruct(Ycx7 input ctxt s0 k h D Site)as(bs' &hp' &B' &H' &KeyEnd&Layout).
rewrite Bs in B';injection B' as<-;unfold Yn in H';rewrite H in H';injection H' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaR _ _(proj1 header_excludes_system)YgG(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YgG,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start YgG entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(Yas _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YyM start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(Ycx4 input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(YcpA entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YgG,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(Ycp9 input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(YcwY(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(Ycm8 h _ bs Layout).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros a Lo Top;apply Keep;lia.
Qed.
End QaZJ.
Module QaZK.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdf QcN Qhp Qac QhI Qan Qar Qjg Qjh QhL QaB QgP QaZJ Qgn QaZ1.
Definition Ycx9 {F}(s:state 64 F)(si pl:word 64) :=memory s si=Word pl/\YcwV(memory s)pl.
Lemma YcxA {F}(s t:state 64 F)si pl(hi:word 64):Ycx9 s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi -> (forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->Ycx9 t si pl.
Proof.
intros(Obj&Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(YcwY(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hi);lia.
Qed.
Import QgT Qaz.
Theorem YcxB input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists s hdr si pl bs,reached QG.entry_call start Yn2 s/\reached Yn2 s(Yh guestFn_process_unchecked_system_transaction)sys/\ YZ s/\YaJ(w2n hdr)(globals s) /\YcO s hdr/\Ya s(strlit "si")si/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yis start si/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycx9 s si pl/\w2n(YE bs)+64<=w2n hdr/\YsL s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycx8 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(h&hdr&ret&fin&si&pl&bs&Digit&Bind&At&End&Si&Front&Gap&PlHi&BsHi&Floor&Bs&Tab&Obj&Slice&KeyEnd&Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip YqJ)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Ycoo panLang.Skip YqJ out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s&Skip&Hit&Next).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YcrG start out sys hdr lower M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)as(v&Visit&Rest&Av&Fv&Sv&Kv&Tv).
destruct(YcrJ start v sys hdr M Visit Rest Av Fv Tv)as(last&Reach&Tail&Al&Fl&Sl&Kl&Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite<-(proj2(Yaf _ _(proj1 block_pointer_after_init)Yn2 last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(YcxA out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(Ycm8 out last bs Group).
+rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QaZK.
Module QaZL.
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
Import QT QN Qae QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QmQ Qav Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbs QG Qd4 Qmf QeI Qa6.
Example validation_before_workspace_exclusion:List.forallb(YaD(Ylo "validate_header")YdE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcxC {F} a b(s u:state 64 F)p:code s=Yi ->Ylo "validate_header" (Seq a b)=false ->excludes_site(Ylo "validate_header")YdE a=true ->Ylo "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem YcxD {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->Ylo "validate_header" p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcC start)ws/\FLOOKUP(globals u)Yiu=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcxC YgO _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcxC YnI _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcxC Yn3 _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcxC mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcxC YD5 _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq YbfS after_workspace)e p u)in T5.
destruct(YcxC YbfS _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y2M,a)=(None,e))by(unfold Y2M;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbfW _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yiu=Some(ValWord(n2w 0))).
{ rewrite(YbfX Y2M _ _(proj1 Ma)eq_refl Before),(YbfX YgO entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(YbfU e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QaZL.
Module QaZM.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QcN Qbs Qac Qak QeV QhI Qan QaB QgP Qjn QiO QaA Qmf QaZK QaZL QaYE QgT Qaz.
Theorem YcxE input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hdr si pl bs,reached QG.entry_call start Ypi out/\reached Ypi out(Yh guestFn_process_unchecked_system_transaction)sys/\ YaJ(w2n hdr)(globals out) /\YcO out hdr/\Ya out(strlit "si")si/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycx9 out si pl/\w2n(YE bs)+64<=w2n hdr/\YsL out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YcxB input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next& (hp&fp&sp&P&O) & (floor&Ptr&Low&High) &T&Si&B&Digit&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcxD start s Yn2 M(Yaa _ _ _ D) (YHD _ _ D)eq_refl Visit)as(ws&HpW&W).
specialize(Digit ws HpW).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M(Yaa _ _ _ D)Visit)as Sc.
change(reached(Seq YKf Ypi)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _(proj1 header_excludes_system)YKf _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YKf,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Normal)]]. }
assert(Writes:YcrR en ws)by(exact(YctT start en ws M At W)).
destruct(YcrS en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
destruct(YcrT en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_&Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YyA,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
*apply(YcxA s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
*apply(Ycm8 s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End QaZM.
Module QaZN.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbw QgW QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf QcN Qac QhI Qan QaI QaB Qi7 Qiz QiC Qbl QcA QeT Qbw Qag Qc6 Qdd QaZK QaZM QgP QgT Qaz.
Theorem YcxF input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hdr si pl bs,reached QG.entry_call start YAn t/\reached YAn t(Yh guestFn_process_unchecked_system_transaction)sys/\ YaJ(w2n hdr)(globals t) /\YcO t hdr/\Ya t(strlit "si")si/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\Ycx9 t si pl/\w2n(YE bs)+64<=w2n hdr/\YsL t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(YcxE input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Site&Next& (floor&Ptr&Low&High) &Table&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctX start s lower M(Yaa _ _ _ D)Prior Saved Site ltac:(pose proof(Yas _ _ _ _ Next);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YctV _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Ch&SlotCheck);destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
rewrite(YnB _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavD _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylo "execute_block")Ypi,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycpl s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(YqT s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+apply(YcxA s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+apply(Ycm8 s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QaZN.
Module QfU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QZ.
Open Scope N_scope.
Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=Ya s(strlit "pl")pl/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl/\w2n pl+64<=w2n bs/\ sourceBase<=w2n rows/\w2n rows+44*w2n n<=w2n bs/\Yl s pl 48=panSem.Word rows/\Yl s pl 56=panSem.Word n.
End QfU.
