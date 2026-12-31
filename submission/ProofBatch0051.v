From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0012 ProofBatch0010 ProofBatch0001 ProofBatch0007 ProofBatch0035 ProofBatch0009 ProofBatch0042 ProofBatch0041 ProofBatch0028 ProofBatch0036 ProofBatch0005 ProofBatch0024 ProofBatch0021 ProofBatch0011 ProofBatch0006 ProofBatch0014 ProofBatch0045 ProofBatch0043 ProofBatch0013 ProofBatch0050 ProofBatch0034 ProofBatch0017 ProofBatch0023 ProofBatch0004 ProofBatch0032 ProofBatch0038 ProofBatch0025 ProofBatch0026 ProofBatch0008 ProofBatch0018 ProofBatch0029 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0039 ProofBatch0046 ProofBatch0022 ProofBatch0047 ProofBatch0049 ProofBatch0020 ProofBatch0040 ProofBatch0044 ProofBatch0037 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
Module QaUo.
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
Import QN QT QU QaN Qdc QJ QQ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qaz Qad Qae QaLP.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaI1 QaLP QaIk QaIM Qw4 Qaz.
Lemma YcgP mem si lo hi scratch:w2n lo<=w2n hi ->YcJ3 mem si lo scratch ->YcJ3 mem si hi scratch.
Proof. intros Gap(S&H&pl&rq&n&Ptr&V&N&R&Sr&Gr&Counts&P);split;[exact S|];split;[lia|].
exists pl,rq,n;split;[exact Ptr|];split;[exact V|];split;[exact N|];split;[exact R|];split;[exact Sr|];split;[lia|];split;[exact Counts|];exact(YcJ1 _ _ _ _ _ Gap P).
Qed.
Lemma YcgQ(si out:word 64)pc ls rt:lookup_code Yi(strlit "htr_new_payload_request")[ValWord si;ValWord out]=Some(pc,(ls,rt)) ->pc=Y1i/\ls=(FEMPTY|+ (strlit "si",ValWord si) |+ (strlit "out",ValWord out)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Y1i,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem YcgR {F}(s t:state 64 F)si out hp scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ3(memory s)si hp scratch ->evaluate(payload_hash_call,s)=(None,t) ->Yc66 s t hp scratch out.
Proof.
intros M H Hi Si O Sc Fit I E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YcgQ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(YcJ4 en z hp si out scratch val M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QaUo.
Module QaUp.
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
Import QN QT QaN QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaI1 QaS.
Local Opaque guestAst evaluate_decls.
Import QoF Qfm Qc4 Qav Qaq.
Definition YcgS(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "verify_stateless_new_payload")|_=>false end.
Example verify_writer_check:forallb(YaG YcgS Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcgT {F}(s t:state 64 F)low:mapped s ->YaK low(globals s) ->evaluate(payload_hash_call,s)=(None,t) ->YaK low(globals t).
Proof.
intros M Floor Hash.
assert(Path:reached hash_then_verify s Ya1l t)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Hash)]).
refine(YnV hash_then_verify s low(proj1 M)_ YcgS verify_writer_check ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Floor Ya1l t Path eq_refl).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)hash_then_verify s q y(proj1 M)ltac:(vm_compute;reflexivity)Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaUp.
Module QaUq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qbq QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qas Qva Qav Qbo Qlq QG QcS Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QaHB QcS Qlq Q7f QxO Qbq Qkj Qas QhC QbE QtD.
Definition decoder_entry_arenas p:=forall F(s u:state 64 F),mapped s ->Y7 s ->reached p s YgX u ->Y7 u.
Definition YcgU f:=negb(bool_decide(f=strlit "main")).
Example decoder_only_main:forallb(YaG decode_mark YcgU)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded p:excludes_site decode_mark YcgU p=true ->decoder_entry_arenas p.
Proof.
intros Q F s u M P R;pose proof(YaS _ _ decoder_only_main p s YgX u(proj1 M)Q R)as X;discriminate X.
Qed.
Lemma YcgV:decoder_entry_arenas YgX.
Proof.
intros F s u M P R;destruct(Ya4 _ _ _ _ R)as[(_& ->)|(q&z&Edge&Tail)];[exact P|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ decoder_only_main _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail)end.
- exfalso;lazymatch type of Tail with reached ?b ?en _ _=>pose proof(YaS _ _ decoder_only_main b en YgX _(YfB _ _ _ _(proj1 M)Edge)eq_refl Tail)as Bad;discriminate Bad end.
Qed.
Lemma YcgW a b:@decoder_entry_arenas a ->(forall F,@YaD3 F a) ->decoder_entry_arenas b ->decoder_entry_arenas(Seq a b).
Proof.
intros L Keep R F s u M P Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&z&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst;[eapply L;eassumption|].
match goal with E:evaluate(a,_)=_|-_=>exact(R F _ u(YI _ _ _ _ E M)(Keep F _ _ _ M P E Logic.I)Tail)end.
Qed.
Lemma YcgX a b:decoder_entry_arenas a ->excludes_site decode_mark YcgU b=true ->decoder_entry_arenas(Seq a b).
Proof.
intros L Ex F s u M P Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&z&Edge&Tail)];[discriminate Bad|].
assert(Cz:code z=Yi)by(eapply YfB;[exact(proj1 M)|exact Edge]).
inversion Edge;subst;[eapply L;eassumption|];pose proof(YaS _ _ decoder_only_main _ _ YgX _ Cz Ex Tail)as Bad;discriminate Bad.
Qed.
Lemma YcgY k sh e p:decoder_entry_arenas p ->decoder_entry_arenas(Dec k sh e p).
Proof.
intros Next F s u M P Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u M P Tail)end.
Qed.
Lemma YcgZ k sh args q:decoder_entry_arenas q ->decoder_entry_arenas(DecCall k sh(strlit "alloc")args q).
Proof.
intros Next F s u M P Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&z&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ decoder_only_main _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>exact(decoder_excluded _ Ex F en _ M P Tail)end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end;rewrite(proj1 M)in L.
match goal with E:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>lazymatch type of Tail with reached _ ?bound _ _=>exact(Next F bound u(YI _ en _ _ E M) (Yafg _ _ _ _ L(dec_clock s)mid _ M P E)Tail)end end.
Qed.
Lemma Ycga:decoder_entry_arenas YoI.
Proof.
unfold YoI,Yp4;cbn[guestFn_main body].
repeat first[apply YcgX;[exact YcgV|vm_compute;reflexivity] |apply YcgY|apply YcgZ|apply YcgW;[apply decoder_excluded;vm_compute;reflexivity|intro F;apply(YvQ _ YJD);vm_compute;reflexivity|]].
Qed.
Theorem Ycgb {F}(start d:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgX d ->Y7 d.
Proof.
intros M Base Path;destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&z&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>change(reached(Seq Ygu YoI)en YgX d)in Tail;destruct(Yc0n Ygu YoI en d YgX(proj1 M)eq_refl eq_refl Tail)as(a&Init&Rest);exact(Ycga F a d(YI _ en _ _ Init M)(YyQ en a M Base Init)Rest)end.
Qed.
End QaUq.
Module QaUr.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav.
Import alignment.
Import Qan QlJ QaS Qcm QoF Qfm QaHB.
Theorem Ycgc {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call s p u ->Yb5 u Yc2 Yc1 YG/\YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yc0n Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yc0n Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yc0n YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
split;[exact(Y9K entry a b c M Base Mem Sha Sponge p u T3)|].
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnV YE8 c(w2n YG)Cc _ decode_mark ltac:(vm_compute;reflexivity)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaUr.
Module QaUs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import Qbq QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qas Qva Qav Qbo Qan QlJ Qcm QG Qaw Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qav Qae Qad.
Import alignment.
Import Q7f QxO Qbq Qaw Qkj Qas QhC QbE QaUq QaUr QdR Qcm QlJ Qan Qag QaI1 Qac.
Definition Ycgd:=invokes_name(strlit "htr_new_payload_request").
Example payload_hash_unique_call:forallb(YaG Ycgd YcgU)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycge {F}(c h:state 64 F):mapped c ->Y7 c ->reached Yom c payload_hash_call h ->Y7 h.
Proof.
intros M A R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&z&E&Tail)];[discriminate Bad|].
unfold Yom in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ payload_hash_unique_call _ _ _ _ _ _(proj1 M)H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ payload_hash_unique_call _ en _ _(proj1 M)Ex Tail)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&L&_)end;rewrite(proj1 M)in L.
match goal with Call:evaluate(_,?en)=(Some(panSem.Return _),?mid)|-_=>pose proof(Yafg _ _ _ _ L(dec_clock c)mid _ M A Call)as Az;pose proof(YI _ en _ _ Call M)as Mz end.
destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(q&v&Step&More)];[discriminate Bad|].
inversion Step;subst.
+destruct(Ya4 _ _ _ _ More)as[(_& <-)|(pc2&u2&Edge&Later)];[exact Az|].
inversion Edge;subst.
match goal with H:QJ.entry_call ?source _ _ _ _ _|-_=>pose proof(YeL _ _ payload_hash_unique_call source _ _ _ _ _(proj1 Mz)H eq_refl)as Ex end.
lazymatch type of Later with reached _ ?en _ _=>pose proof(YaS _ _ payload_hash_unique_call _ en _ _(proj1 Mz)Ex Later)as Bad;discriminate Bad end.
+assert(Cv:code v=Yi)by(lazymatch type of Step with child_run ?src ?st ?dst ?v=>exact(YfB src st dst v(proj1 Mz)Step)end).
pose proof(YaS _ _ payload_hash_unique_call Ya1l v payload_hash_call h Cv eq_refl More)as Bad;discriminate Bad.
Qed.
Local Opaque guestAst Yi evaluate functions.
Lemma Ycgf {F}(d c h t:state 64 F)key:mapped d ->evaluate(YgX,d)=(None,c) ->reached Yom c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->YbKm key=true ->keeps_key key YUR YgX=true ->keeps_key key YUR Yom=true ->keeps_key key YUR payload_hash_call=true ->FLOOKUP(globals t)key=FLOOKUP(globals d)key.
Proof.
intros Md Dec Path Hash T Q1 Q2 Q3;pose proof(YI _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
exact(eq_trans(Yap key YUR T(payload_hash_call,h) (proj1 Mh)Q3 _ _ Hash) (eq_trans(proj2(Yaj key YUR T Yom c payload_hash_call h(proj1 Mc)Q2 Path)) (Yap key YUR T(YgX,d) (proj1 Md)Q1 _ _ Dec))).
Qed.
Example input_hash_key_checks:forallb(fun k=>keeps_key k YUR YgX&&keeps_key k YUR Yom&&keeps_key k YUR payload_hash_call)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycgg {F}(d c h t:state 64 F)st pad frontier:mapped d ->evaluate(YgX,d)=(None,c) ->reached Yom c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->Yb5 d st pad frontier ->Yb5 t st pad frontier.
Proof.
intros Md Dec Path Hash(St&Pad&Layout);pose proof(YI _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ss&Sp).
assert(L:forall key,YbKm key=true ->In key(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals d)key).
{ intros key T Incl;pose proof((proj1(forallb_forall _ _)input_hash_key_checks)key Incl)as Q;apply andb_true_iff in Q as(Q&C);apply andb_true_iff in Q as(A&B).
exact(Ycgf d c h t key Md Dec Path Hash T A B C). }
split;[exact(eq_trans(L(strlit "keccak_st")Ss ltac:(cbn;auto))St)|];split;[exact(eq_trans(L(strlit "keccak_pad")Sp ltac:(cbn;auto))Pad)|exact Layout].
Qed.
Theorem Ycgh {F}(start d c h t:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c payload_hash_call h ->evaluate(payload_hash_call,h)=(None,t) ->Yn d base ->Y7 t/\Yb5 t Yc2 Yc1 YG/\ w2n YG<=w2n base<=w2n Yy.
Proof.
intros M Base Site Dec Path Hash Hp;pose proof(path_mapped _ _ _ _ M Site)as Md.
pose proof(YI _ _ _ _ Dec Md)as Mc;pose proof(path_mapped _ _ _ _ Mc Path)as Mh.
pose proof(Ycgb start d M Base Site)as Ad.
pose proof(Qaw.YbKq d c Md Ad Dec)as Ac.
pose proof(Ycge _ _ Mc Ac Path)as Ah.
split;[exact(YvQ _ YJD payload_hash_call ltac:(change(YzW(strlit "htr_new_payload_request")=true);apply(proj1(forallb_forall _ _)YbKj);cbn[YbKi map List.In];tauto)h t None Mh Ah Hash Logic.I)|].
destruct(Ycgc start d YgX M Base eq_refl Site)as((St&Pad&Layout) &hp&Ptr&Low&Cap).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-;split;[|auto].
apply(Ycgg d c h t _ _ _ Md Dec Path Hash);unfold Yb5;auto.
Qed.
End QaUs.
Module QaUt.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax QaN QJ QaNB Qam QaM QaH Qdb.
Definition witness_binding name:=match find_binding name(Yh guestFn_decode_stateless_input)with|Some b=>b|None=>panLang.Skip end.
Definition Ycgi(p:prog 64):=match p with DecCall _ _ _ args _=>args|_=>[]end.
Definition Ycgj(p:prog 64):=match p with DecCall _ _ _ _(Seq _(Seq _ b))=>b|_=>panLang.Skip end.
Definition list_field name idx off:=panLang.Store(increment(strlit "si")(n2w off))(RField idx(Var Local name)).
Definition Ycgk name off args tail:=DecCall name(Comb[One;One])(strlit "decode_bytes_list")args(Seq(list_field name 0 off)(Seq(list_field name 1(off+8))tail)).
Lemma Ycgl {F} root(start s t:state 64 F)name off args tail si ret(Gprop:fmap varname(v 64)->Prop): (forall(entry z:state 64 F)val,code entry=Yi ->memaddrs entry=memaddrs s ->Gprop(globals entry) ->evaluate(Yh guestFn_decode_bytes_list,entry)=(Some(panSem.Return val),z) ->Gprop(globals z)) ->Gprop(globals s) ->name<>strlit "si" ->code s=Yi ->Ya s(strlit "si")si ->reached root start(Ycgk name off args tail)s ->evaluate(Ycgk name off args tail,s)=(Some(panSem.Return ret),t) ->exists u last n,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory u(si+n2w(off+8))%w=panSem.Word(n2w n) /\2*n+2<dimword 64/\Gprop(globals u) /\Ya u(strlit "si")si/\memory t=memory last/\n<1073741824.
Proof.
intros Keep Init Ne C Si Path E;destruct(Yzo _ _ _ _ _ _ _ _ _ _ Path E)as(vs&b&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Body).
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(YcQE _ _ _ _ _ _ _ _ Fn Look)as Eq;subst b.
destruct(YcQG(set_locals ls(dec_clock s))z val C Call)as(a&n& -> &Small).
assert(Fit:2*n+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YcY _ _ _ _ _ _ Body)as(mid&First&Next).
destruct(YcY _ _ _ _ _ _ Next)as(u&Second&Tail).
destruct(Ybl _ _ _ _ First)as(L&G).
assert(P:Ya mid(strlit "si")si)by(unfold Ya;rewrite L;apply Yat;assumption).
assert(V:FLOOKUP(locals mid)name=Some(panSem.RStruct[a;ValWord(n2w n)]))by(rewrite L;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Q:eval mid(RField 1(Var Local name))=Some(ValWord(n2w n)))by(cbn[eval];rewrite V;reflexivity).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w(off+8))P)Q Second)as(_&Saved&_).
destruct(Ybl _ _ _ _ Second)as(L2&G2).
assert(Gu:Gprop(globals u))by(rewrite G2,G;exact(Keep(set_locals ls(dec_clock s))z _ C eq_refl Init Call)).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L2;exact P).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&b2&ls2&rt2&val2&z2&last2&A2&Lk&C2&B2& ->).
rewrite Args in A2;injection A2 as<-;rewrite C,Look in Lk;injection Lk as Be Le Re;subst b2 ls2 rt2.
change(evaluate(Yh guestFn_decode_bytes_list,set_locals ls(dec_clock s))=(Some(panSem.Return val2),z2))in C2;rewrite Call in C2;injection C2 as<- <-;unfold bound in Body;rewrite Body in B2;injection B2 as<-.
exists u,last,n;split;[eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)]|repeat first[assumption|split|reflexivity]].
Qed.
Example witness_store_sites:witness_binding(strlit "st0")=Ycgk(strlit "st0")40(Ycgi(witness_binding(strlit "st0")))(Ycgj(witness_binding(strlit "st0"))) /\ witness_binding(strlit "cd")=Ycgk(strlit "cd")56(Ycgi(witness_binding(strlit "cd")))(Ycgj(witness_binding(strlit "cd"))).
Proof. split;reflexivity. Qed.
End QaUt.
Module QaUu.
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
Import QaN QJ QaUt QaGp QaGv QaGm QaS Qdd QQ QG Qac Qa2 Qaa.
Definition Ycgm floor(scratch:word 64)gs:=YaK floor gs/\FLOOKUP gs(strlit "ssz_offs")=Some(ValWord scratch).
Lemma Ycgn {F} floor scratch(s t:state 64 F)ret:mapped s ->Ycgm floor scratch(globals s) ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->Ycgm floor scratch(globals t).
Proof.
intros M(Floor&Sc)Call;split.
- pose proof(Yql(F:=F)_(Ytj floor)_(decoder_heap_sound floor) (Yh guestFn_decode_bytes_list)ltac:(vm_compute;reflexivity))as K.
exact(K s t _ M Floor Call Logic.I).
- rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6) (Yh guestFn_decode_bytes_list)eq_refl s t _(proj1 M)Call);exact Sc.
Qed.
Lemma Ycgo first name: (first=56/\name=strlit "st0") \/ (first=72/\name=strlit "cd") ->YbzZ first[] (Ycgj(witness_binding name)).
Proof. intros[(-> & ->)|(-> & ->)];verify_input_tail. Qed.
Theorem Ycgp {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start(witness_binding name)s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->Ycgm(w2n si+off+16)scratch(globals s) ->evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M At P Fits Low G E;pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Shape:witness_binding name=Ycgk name off(Ycgi(witness_binding name))(Ycgj(witness_binding name)))by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
rewrite Shape in At,E.
destruct(Ycgl QG.entry_call start s t name off(Ycgi(witness_binding name))(Ycgj(witness_binding name))si ret(Ycgm(w2n si+off+16)scratch)ltac:(intros en z val C Dom;apply Ycgn;split;[exact C|rewrite Dom;apply Ms])G ltac:(destruct Choice as[(-> &_)|(-> &_)];discriminate) (proj1 Ms)P At E)as(u&last&n&R&Tail&Cell&Small& (Floor&Scratch) &Si&End&Width).
set(a:=(si+n2w(off+8))%w)in*.
assert(A:w2n a=w2n si+(off+8))by(unfold a;apply Yo;destruct Choice as[(_& ->)|(_& ->)];lia).
assert(Frame:YbzZ(off+16) [] (Ycgj(witness_binding name)))by(apply Ycgo;destruct Choice as[(-> & ->)|(-> & ->)];auto).
exists n;split;[|exact Width];rewrite End.
rewrite(Frame F start u last si a scratch ret M R);[exact Cell| |exact Fits|lia|left;lia|exact Tail].
split;[exact Si|];split;[intros k sh Bad;discriminate Bad|];split;[exact Scratch|replace(w2n a+8)with(w2n si+off+16)by lia;exact Floor].
Qed.
End QaUu.
Module QaUv.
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
Import QaN QJ QaUt QaGv QaGm QaS Qdd Qbq QQ QG Qac Qa2 QaUu Qcz Qfv Qbp.
Definition Ycgq name(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=name)|_=>false end.
Theorem Ycgr {F}(start s t:state 64 F)p name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->prefix_target(Ycgq name)[strlit "si"]p=Some(witness_binding name) ->arena_check YbzP(before_mark(Ycgq name)p)=true ->call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(Ycgq name)p)=true ->mapped start ->reached QG.entry_call start p s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->Ycgm(w2n si+off+16)scratch(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice P Credit Safe M At Si Fits Low(Floor&Sc)E.
destruct(Yg9 _ _ _ _ P _ _ _ _ _ At E)as(b&last&Path&R&Slots&Body).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Gl).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(prefix:=before_mark(Ycgq name)p)in*.
pose proof(Yql _(Ytj _)_(decoder_heap_sound _)prefix Credit s pre _ Ms Floor Cut Logic.I)as Bound.
pose proof(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6)prefix Safe s pre _(proj1 Ms)Cut)as CC.
pose proof(f_equal snd Gl)as G;change(globals pre=globals b)in G.
destruct(Ycgp start b last name off si scratch ret Choice M R ltac:(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Si)Fits Low ltac:(split;rewrite<-G;[exact Bound|rewrite CC;exact Sc])Body)as(n&Cell&Small).
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(z&Out&Keep);rewrite E in Out;injection Out as<-.
exists n;split;[rewrite(f_equal fst Keep:memory t=memory last);exact Cell|exact Small].
Qed.
End QaUv.
Module QaUw.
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
Import QaN QJ QaGv QQ QG QaUu QaUv QaGe.
Theorem Ycgs {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start Y6b s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->Ycgm(w2n si+off+16)scratch(globals s) ->evaluate(Y6b,s)=(Some(panSem.Return ret),t) ->exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice;apply(Ycgr start s t Y6b name off si scratch ret Choice);destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End QaUw.
Module QaUx.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QJ QaGv QQ QG.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qae Qah QaUw QT2 QaJD Qad QQ Qkj.
Theorem Ycgt input start final base scratch name off: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->Yc9L input start final base scratch ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists n,memory final(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M(b&z&len&ret&At&E&Last&Np&Len&Si&Sc&H&Room&Away&Sep&Fit&Bytes)si.
fold si in At,E,Last,Np,Len,Si,Sc,H,Room,Away,Sep,Fit,Bytes;set(pl:=Yac si(n2w 96))in H,Sep,Fit;rewrite Last.
apply(Ycgs start b z name off si scratch ret Choice M).
- exact At.
- exact Si.
- change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia.
- destruct Choice as[(_& ->)|(_& ->)];lia.
- split;[exists pl;split;[exact H|destruct Choice as[(_& ->)|(_& ->)];lia]|exact Sc].
- exact E.
Qed.
Local Opaque guestAst evaluate_decls.
Theorem Ycgu input ctxt s0 k s t base name off: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->Yn s base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice D At E Hp;destruct(Yc1A input ctxt s0 k s t D At E)as(b&scratch&Hb&Bytes).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yc9M input(set_clock k s0)t base scratch M Bytes)as(_&View).
exact(Ycgt input _ t base scratch name off Choice M View).
Qed.
End QaUx.
Module QaUy.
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
Import Qam QN QT QU Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo Qfh QgJ QaJ4 QaJ8 QaJ7 QaH QaM.
Lemma Ycgv {F}(s t:state 64 F)arr h n:w2n arr+16*n<=dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->Ycfb s arr h n ->Ycfb t arr h n.
Proof.
intros Fit Keep Values j J;destruct(Values j J)as(p&l&A&B&V).
assert(X:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yo;lia).
assert(Y:w2n(Ypl arr j)=w2n arr+(16*j+8))by(unfold Ypl;apply Yo;lia).
exists p,l;split;[rewrite Keep;[exact A|lia|lia]|split;[rewrite Keep;[exact B|lia|lia]|exact V]].
Qed.
Theorem Ycgw {F}(s t:state 64 F)pl arr h n out:Ya s(strlit "pl")pl ->FLOOKUP(locals s)(strlit "txs")=Some(Yc8u arr n) ->w2n pl+136<dimword 64 -> (0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->Ycfb s arr h n ->evaluate(Yc91,s)=(Some(panSem.Return out),t) ->exists u,memory u(pl+n2w 32)%w=panSem.Word arr/\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\Ycfb u arr h n/\ (forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s/\globals u=globals s/\ evaluate(Yc96,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcY _ _ _ _ _ _ E)as(b&Put&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(u&Save&End).
destruct(Ybl _ _ _ _ Put)as(Lb&Gb);destruct(Ybl _ _ _ _ Save)as(Lu&Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbS s b _ _ _ _(Ybh s(strlit "pl")pl(n2w 32)P)F0 Put)as(_&W0&R0).
destruct(YbS b u _ _ _ _(Ybh b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_&W1&R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
destruct(N.eq_dec n 0)as[->|Nonzero];[intros j J;lia|].
apply(Ycgv s u arr h n Span);[|exact Sizes].
intros a Low High;apply Frame;intro Eq;subst a;rewrite Yo in Low by lia;specialize(Apart ltac:(lia));lia.
Qed.
End QaUy.
Module QaUz.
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
Import QN QT QU QQ Qbb Qax Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo QaGU Q4L QaJ7 Qfh Q5y QaGQ QaS QJ Qae QaJ4.
Theorem Ycgx {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n YG<=w2n p ->w2n p+w2n hi+8<=w2n hp ->evaluate(YbyU,s)=(Some(panSem.Return out),t) ->exists arr n(b last:state 64 F),n<1073741824/\Ycfb b arr hp n/\(0<n ->arr=hp) /\ YaK(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Yc8u arr n) /\ (forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\ (forall start,mapped start ->reached QG.entry_call start YbyU s ->8<=w2n hp ->Ybxr s b hp) /\ evaluate(Yc91,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc92;Yc93;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc92 Yc93 loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc94 _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n lo)at 1;apply Yo;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycfc en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B ltac:(lia)ltac:(lia)Call)as(arr&n& -> &Small&Sizes&Where&Heap)end.
lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YI _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start Ybxg st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);exact(YbyD start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End QaUz.
Module QaV0.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo QaUy Qfh QaUz QaGU QaLG Qae.
Theorem Ycgy {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->w2n YG<=w2n base ->w2n base+w2n wd+8<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->evaluate(YbyU,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\exists arr n top,memory t(pl+n2w 32)%w=Word arr/\memory t(pl+n2w 40)%w=Word(n2w n) /\ n<1073741824/\(0<n ->arr=hp) /\Yn t top/\w2n arr+16*n<=w2n top<=w2n Yy/\Ycfb t arr hp n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(Ycgx s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)as(arr&n&b&last&Small&Values&Where& (top&Htop&Span) &Tx&Local&Mb&_&Body&Mem&Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
destruct(Ycgw b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia)Values Body)as(u&Ptr&Cnt&V&_&Lu&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
destruct(YcIa u last pl len bal wd out C(Inherit(strlit "pl")pl ltac:(discriminate)P)(Inherit(strlit "len")len ltac:(discriminate)L) (Inherit(strlit "o_bal")bal ltac:(discriminate)B)(Inherit(strlit "o_wd")wd ltac:(discriminate)W)Dim End)as(Out&G&_&_&Keep).
split;[exact Out|exists arr,n,top;rewrite<-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite Yo by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite Yo by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold Yn;rewrite<-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(Ycgv u t arr hp n ltac:(pose proof(w2n_lt top);lia));[|exact V].
intros a A Z;rewrite<-Mem,Keep;[reflexivity|right;specialize(Sep ltac:(lia));lia].
Qed.
End QaV0.
Module QaV1.
Import QaCq.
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
Import QN QT QU Qdc QQ QYJ QYI Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q4B QaCy Qa7d QJ Qaa QaZ Qa7c QaD0 Qad QaD1 QdP Qa2l QaD2 Qgv Qa1 QqB Q2k QP1 Qc8 QaD5 QmY.
Lemma Ycgz {F} cmd lo hi a:@YbET F cmd lo hi ->a+hi+56<dimword 64 -> @YQ4 F cmd a(a+hi).
Proof.
intros H Room s t base top p M P Pos Hp Range E;set(off:=w2n p-w2n base).
assert(Sum:w2n base+off=w2n p)by(unfold off;lia).
assert(Ptr:(base+n2w off)%w=p)by(rewrite<-(n2w_w2n base)at 1;rewrite word_add_n2w,Sum,n2w_w2n;reflexivity).
assert(Inputs:YbES s base top off)by(split;[apply M|split;[rewrite Ptr;exact P|auto]]).
destruct(H s t base top off Inputs ltac:(lia)E)as(j&Bound&Q&G&Mem).
exists(base+n2w j)%w;split;[exact Q|rewrite Yo by lia;split;[lia|auto]].
Qed.
Lemma Ych0 {F} a:a+21+56<dimword 64 ->@YQ4 F(Seq YbEe cursor_advance)a(a+21).
Proof.
intro Room;apply(Ycgz _ 1);[|exact Room].
intros s t base top offset I Fit E;destruct(Ya1 _ _ _ _ E)as(u&C&A);exact(YbEf _ _ _ _ _ _ I Fit C A).
Qed.
Lemma Ych1 {F}:@YQ4 F(Seq YbgC cursor_advance)(w2n Yy+181)(heapEnd+31).
Proof.
apply YbgS;intros s t p M P Fit E;destruct(Ya1 _ _ _ _ E)as(u&Call&Advance).
destruct(YbEc _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(YwQ 192))as[src|]in Args;[|discriminate Args];destruct(eval s(YwQ 200))as[num|]eqn:Nn in Args;[injection Args as<-|discriminate Args].
destruct(Yhi _ _ _ Nn)as(len& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn':Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:w2n Yy+512<heapEnd/\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
destruct(YbHG entry z p len val M D Nn' ltac:(lia)Run)as(k&Bound&End& -> &G&Mem).
destruct(YbEd _ _ _ _ k P Advance)as(Q&G' &Mc).
unfold YbHD in End;exists(p+n2w k)%w;split;[exact Q|rewrite Yo by lia;split;[lia|split;[exact(eq_trans G' G)|intros addr H;rewrite Mc;apply Mem;left;exact H]]].
Qed.
Definition Ych2:=match YbDz with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _ q)))=>q|_=>Skip end.
Theorem Ych3 {F}:@Ybh1 F Ych2(w2n Yy+10).
Proof.
apply(Ybh4 YbEK _ _(w2n Yy+19));[reflexivity|reflexivity|apply YbgZ;[lia|apply Ybge;vm_compute;reflexivity]|].
apply(Ybh6(YbEP _)_ _(w2n Yy+52));[reflexivity|reflexivity|apply YbgX;vm_compute;reflexivity|].
apply(Ybh4 fee_fields _ _(w2n Yy+118));[reflexivity|reflexivity|apply(Ycgz _ 1 66(w2n Yy+52)YbEX);vm_compute;reflexivity|].
apply(Ybh6 YbEZ _ _(w2n Yy+127));[reflexivity|reflexivity|apply Ybge;vm_compute;reflexivity|].
apply(Ybh6 YbEe _ _(w2n Yy+148));[reflexivity|reflexivity|apply Ych0;vm_compute;reflexivity|].
apply(Ybh6(YbEP _)_ _(w2n Yy+181));[reflexivity|reflexivity|apply YbgX;vm_compute;reflexivity|].
apply(Ybh6 YbgC _ _(heapEnd+31));[reflexivity|reflexivity|apply Ych1|apply Ybh8].
Qed.
Theorem Ych4 {F} (s t:state 64 F)base top ret:mapped s ->Ya s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(YbDz,s)=(Some(panSem.Return ret),t) -> (256<=w2n base ->Ybfi base ret) /\ (globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros M Buf Hp Range E;destruct(returned_decl _ _ _ _ _ _ _ E)as(body&u&B&R1& ->).
change(eval s(increment(strlit "buf")(n2w 10))=Some body)in B;rewrite(Ybh _ _ _ _ Buf)in B;injection B as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(ptr&v&V&R2& ->);cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ R2)as(tag&z&_&R3& ->).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(w&last&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(B:Ya first(strlit "body")(base+n2w 10)%w/\Ya first(strlit "p")(base+n2w 10)%w)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
assert(Room:w2n Yy+10<dimword 64)by(vm_compute;reflexivity).
destruct(Ych3 first last base top _ ret M(proj1 B)(proj2 B)ltac:(rewrite Yo by lia;lia)Hp Range Tail)as[Result Frame].
split;[intros Low;apply Result;[exact Low|rewrite Yo by lia;lia]|exact Frame].
Qed.
Theorem Ych5 {F} (s t:state 64 F)base top ret:mapped s ->Ya s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->evaluate(YbDz,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof. intros M B H Range E;exact(proj2(Ych4 s t base top ret M B H Range E)). Qed.
End QaV1.
Module QaV2.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QJ Qad QdP Qa2l Qax Qgv QqB QmY QaV1 QaN Qak Qae Qbw.
Theorem Ych6 {F} (s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YbDy,s)=(Some(panSem.Return ret),t) ->exists next,globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n Yy/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite YbE1 in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&v&mid&last&Args&L&Bound&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(Yh guestFn_tx_encode_bound,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YbDx(set_locals ls(dec_clock s))mid _(proj1 M)Bound)as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st)in*end.
assert(P:Yn staged hp)by(unfold Yn;unfold staged;cbn[set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged)by exact(YI _(set_locals ls(dec_clock s))_ _ Bound M).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&fn&params&shape&value&z&end_&A&Look&Alloc&Body& ->).
rewrite(proj1 Ms)in Look;destruct(Yd8 _ _ _ _ _ _ _ _ Yex Look)as(size&V&Arg& ->).
destruct(YdU(set_locals params(dec_clock staged))z size value(proj1 Ms)Arg Alloc)as(base&At&Room&Limit& -> &Mem&Glob).
change(FLOOKUP(globals staged)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yn in P;rewrite P in At;injection At as<-.
specialize(Room Ok).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf)by exact(YI _ _ _ _ Alloc Ms).
assert(Pz:Yn buf(Yac hp size))by(unfold Yn;change(globals buf)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity).
destruct(Ych5 buf end_ hp(Yac hp size)ret Mb Buf Pz ltac:(lia)Body)as(G&Keep).
exists(Yac hp size);split;[change(globals end_=globals s|+ (strlit "heap_ptr",ValWord(Yac hp size)));rewrite G;change(globals buf)with(globals z);rewrite Glob;change(globals(set_locals params(dec_clock staged)))with(globals mid);rewrite(f_equal snd MG:globals mid=globals s);reflexivity|split;[lia|]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem Ych7 {F} (s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists next,globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n Yy/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn[Yh guestFn_encode_transaction body evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(YbDy,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbDy,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exact(Ych6(set_locals ls(dec_clock s))u hp ret M Ptr Ok Run).
Qed.
End QaV2.
Module QaV3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QeE QaT Qa0 Qae Qad Qaa QQ QaV2 QT.
Open Scope N_scope.
Import alignment.
Lemma Ych8 {F}(s t:state 64 F)base lo hi rows:memaddrs t=memaddrs s ->w2n base<=w2n lo -> (forall r,List.In r rows ->w2n base+record_offset r+8<=w2n hi) -> (forall a,w2n base<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Dom;revert lo;induction rows as[|r rs IH];intros lo Lo Fields Cells Rows;[exact Rows|].
destruct Rows as(tab&stop&Begin& [Slot[Range Layout]] &End&Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact End|apply(IH stop);[lia|intros f InF;apply Fields;now right|exact Cells|exact Tail]]]].
split;[destruct Slot as[D C];split;[rewrite Dom;exact D|unfold Yj;rewrite Cells;[exact C|pose proof(Fields r(or_introl eq_refl));rewrite Yo by(pose proof(w2n_lt hi);lia);lia|pose proof(Fields r(or_introl eq_refl));rewrite Yo by(pose proof(w2n_lt hi);lia);lia]]|split;[exact Range|]].
apply(YPh s t stop stop tab _ _ _ Layout(N.le_refl _)Dom);intros off H;unfold Yj;apply Cells;rewrite Yo by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition Ych9 {F}(s:state 64 F)base stop hp:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) /\Yn s hp/\ w2n base+72<=w2n stop/\w2n stop<=w2n hp<=w2n Yy/\ records_in_order s base(Yac base(n2w 72))stop tx_rows.
Lemma YchA {F}(s t:state 64 F)base stop hp next:Ych9 s base stop hp ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yn t next ->w2n hp<=w2n next<=w2n Yy -> (forall a,w2n base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ych9 t base stop next.
Proof.
intros(Ts&Hp&Begin&R&Rows)Dom G Next Limit Keep.
split;[rewrite G;exact Ts|split;[exact Next|split;[exact Begin|split;[lia|]]]].
apply(Ych8 s t _ _ _ _ Dom);[| |intros a Lo L;apply Keep;lia|exact Rows].
{ unfold Yac;rewrite w2n_align;change(w2n base<=w2n((base+n2w 79)%w)/8*8);rewrite Yo by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in R;lia);lia. }
intros r InR;assert(B:record_offset r+8<=72).
{ unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;vm_compute;discriminate. }
lia.
Qed.
Theorem YchB {F}(s t:state 64 F)base stop hp ret:mapped s ->Ych9 s base stop hp ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists next,Ych9 t base stop next.
Proof.
intros M R Run;pose proof R as(_&Ptr&_&Limit&_).
destruct(Ych7 s t hp ret M Ptr(proj2 Limit)Run)as(next&G&Range&Keep).
exists next;apply(YchA s t _ _ hp _ R(proj1(evaluate_invariants _ _ _ _ Run)));[rewrite G,FLOOKUP_UPDATE;reflexivity|unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Range|intros a _ L;exact(Keep a L)].
Qed.
End QaV3.
Module Qrx.
Import QaCq.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Qmh QJ Qad QdP Qa2l Qax Qgv QqB QmY QaV1 QhP Qas QaN Qak.
Theorem YchC {F} (s t:state 64 F)hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbDy,s)=(Some(panSem.Return ret),t) -> (256<=w2n hp ->Ybfi hp ret) /\ (exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite YbE1 in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&v&mid&last&Args&L&Bound&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(Yh guestFn_tx_encode_bound,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YbDx(set_locals ls(dec_clock s))mid _(proj1 M)Bound)as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st)in*end.
assert(P:YaH staged hp fp sp)by(unfold YaH;unfold staged;cbn[set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged)by exact(YI _(set_locals ls(dec_clock s))_ _ Bound M).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&fn&params&shape&value&z&end_&A&Look&Alloc&Body& ->).
rewrite(proj1 Ms)in Look;pose proof Look as K;unfold lookup_code in K;rewrite Yex in K.
destruct(_&&_)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? a ? rest Shape Tail];subst;clear Types;inversion Tail;subst;clear Tail.
destruct a as[[size]| |];try discriminate Shape.
destruct(YAp _ _ _ _(dec_clock staged)z hp fp sp value(proj1 Ms)P Ok Look Alloc)as(-> &Fit&Pz&Oz&Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st)in*end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf)by exact(YI _ _ _ _ Alloc Ms).
destruct(Ych4 buf end_ hp(Yac hp size)ret Mb Buf(proj1 Pz)ltac:(pose proof(proj1(proj2 Oz));split;[lia|assumption])Body)as(Result&G&Keep);split;[exact Result|].
exists(Yac hp size);split;[change(YaH end_(Yac hp size)fp sp);unfold YaH;rewrite G;exact Pz|split;[exact Oz|split;[lia|]]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem YchD {F} (s t:state 64 F)hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbDy,s)=(Some(panSem.Return ret),t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(YchC s t hp fp sp ret M Ptr Ok E)). Qed.
Theorem YchE {F} (s t:state 64 F)hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) -> (256<=w2n hp ->Ybfi hp ret) /\ (exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn[Yh guestFn_encode_transaction body evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(YbDy,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbDy,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exact(YchC(set_locals ls(dec_clock s))u hp fp sp ret M Ptr Ok Run).
Qed.
Theorem YchF {F} (s t:state 64 F)hp fp sp ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\ forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(YchE s t hp fp sp ret M Ptr Ok E)). Qed.
Definition YchG:=match YbDq with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QbJ.
Import ProtectedGlobal Qa2.
Lemma YchH {F}:@global_frame(strlit "bo")F(Yh guestFn_encode_transaction).
Proof. apply(YbP _ _(YbL _ 16));vm_compute;reflexivity. Qed.
End Qrx.
Module QrJ.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QxW QfC QtE QbJ QcX Qmh.
Definition YchI:=YfK(strlit "bo")24.
Definition YchJ:list(exp 64) := [panLang.Load One YchI;Panop Mul[Var Local(strlit "index");Const(n2w 16)]].
Definition Y01(second:bool) :prog 64:=Store(Op asm.Add(if second then YchJ++[Const(n2w 8)]else YchJ)) (RField(if second then 1 else 0) (Var Local(strlit "enc"))).
Definition Yt7:=match YbDq with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Lemma YchK {F} (s:state 64 F)bo array idx(second:bool) :FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yj s bo 24=panSem.Word array ->Ya s(strlit "index")idx ->eval s(Op asm.Add(if second then YchJ++[Const(n2w 8)]else YchJ))=Some(ValWord(if second then(Yn3 array idx+n2w 8)%w else Yn3 array idx)).
Proof.
intros B Dom Cell Ix;pose proof(YMI s YchI _ _(YdJ _ _ _ _ B)Dom Cell)as Read.
unfold YchJ;remember(panLang.Load One YchI)as ptr in*.
destruct second;cbn[List.app eval OPT_MMAP];rewrite Read,Ix.
- change(Some(ValWord(array+((idx*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((array+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(array+((idx*n2w 16)+n2w 0))%w)=Some(ValWord(array+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
End QrJ.
Module QTa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QxW QaM QrJ QaX QJ QU QZ QaH QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Lemma YchL {F}(s u v:state 64 F)bo array i bytes len:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->Yj s bo 24=Word array ->Ya s(strlit "index")(n2w i) -> (bo+n2w 24)%w<>Yn3 array(n2w i) ->FLOOKUP(locals s)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]) ->evaluate(Y01 false,s)=(None,u) ->evaluate(Y01 true,u)=(None,v) ->globals v=globals s/\memaddrs v=memaddrs s/\be v=be s/\ forall a,a<>Yn3 array(n2w i) ->a<>(Yn3 array(n2w i)+n2w 8)%w ->memory v a=memory s a.
Proof.
intros Bo D Cell Id Sep Enc First Second.
pose proof(YchK s bo array(n2w i)false Bo D Cell Id)as Addr.
assert(V0:eval s(RField 0(Var Local(strlit "enc")))=Some(ValWord bytes))by(cbn[eval];rewrite Enc;reflexivity).
destruct(YbS _ _ _ _ _ _ Addr V0 First)as(_&_&Keep).
destruct(Ybl _ _ _ _ First)as(Lu&Gu).
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Gu;exact Bo).
assert(Du:memaddrs u(bo+n2w 24)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ First));exact D).
assert(Cu:Yj u bo 24=panSem.Word array)by(unfold Yj;rewrite Keep by exact Sep;exact Cell).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Id).
pose proof(YchK u bo array(n2w i)true Bu Du Cu Iu)as Addr2.
assert(V1:eval u(RField 1(Var Local(strlit "enc")))=Some(ValWord len))by(cbn[eval];rewrite Lu,Enc;reflexivity).
destruct(YbS _ _ _ _ _ _ Addr2 V1 Second)as(_&_&Keep2).
destruct(Ybl _ _ _ _ Second)as(Lv&Gv).
destruct(evaluate_invariants _ _ _ _ First)as(Du' &_&Bu' &_).
destruct(evaluate_invariants _ _ _ _ Second)as(Dv' &_&Bv' &_).
split;[exact(eq_trans Gv Gu)|split;[exact(eq_trans Dv' Du')|split;[exact(eq_trans Bv' Bu')|]]].
intros a A B;rewrite Keep2,Keep by assumption;reflexivity.
Qed.
End QTa.
Module QaV4.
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
Import QbX QaX.
Import lemmas.
Import asm.
Import QaN Qdc QaJ1 Q4L QgJ Qaa.
Definition YchM(mem:word 64->word_lab 64)(arr p:word 64)limit n:=forall j,j<n ->exists lo hi,lo<=hi<=limit/\ mem(arr+n2w(16*j))%w=panSem.Word(p+n2w lo)%w/\mem(Ypl arr j)=panSem.Word(n2w(hi-lo)).
Lemma YchN {F}(s t:state 64 F)key high low arr p j hi lo limit:Ya s(strlit "arr")arr ->Ya s key(n2w(j+1)) ->Ya s(strlit high)hi ->Ya s(strlit low)lo ->w2n lo<=w2n hi<=limit ->w2n arr+16*(j+1)<=dimword 64 ->YchM(memory s)arr p limit j ->memory s(arr+n2w(16*j))%w=panSem.Word(p+lo)%w ->evaluate(panLang.Store(Ybxp key)(Op Sub[loc high;loc low]),s)=(None,t) ->YchM(memory t)arr p limit(j+1).
Proof.
intros A J H L R Fit Old Open Run.
destruct(Yc8o s t key high low arr j hi lo A J H L(proj1 R)Run)as(W&Frame).
intros k Bound;assert(Pointer:(arr+n2w(16*k))%w<>Ypl arr j).
{ intro Eq;apply(f_equal w2n)in Eq;unfold Ypl in Eq;rewrite !Yo in Eq by lia;lia. }
rewrite Frame by exact Pointer.
destruct(N.eq_dec k j)as[->|Different].
- exists(w2n lo),(w2n hi);rewrite n2w_w2n;auto.
- destruct(Old k ltac:(lia))as(a&b&Size&P&Len);exists a,b;split;[exact Size|split;[exact P|]].
rewrite Frame;[exact Len|];intro Eq;apply(f_equal w2n)in Eq;unfold Ypl in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
End QaV4.
Module QaV5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import lemmas.
Import asm.
Import QaN QgJ Qaa QaV4.
Lemma YchO {F}(s:state 64 F)arr p limit n k(h:word 64):YchM(memory s)arr p limit n ->k<n ->w2n p+limit<=w2n h ->exists ptr len,memory s(arr+n2w(16*k))%w=panSem.Word ptr/\ memory s(Ypl arr k)=panSem.Word len/\w2n p<=w2n ptr/\w2n ptr+w2n len<=w2n p+limit.
Proof.
intros Rows K Fit;destruct(Rows k K)as(a&b&Bounds&P&L).
exists(p+n2w a)%w,(n2w(b-a));split;[exact P|split;[exact L|]].
pose proof(w2n_lt h);rewrite Yo by lia;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
Lemma YchP {F}(s t:state 64 F)arr p limit n:w2n arr+16*n<=dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->YchM(memory s)arr p limit n ->YchM(memory t)arr p limit n.
Proof.
intros Room Keep Old k K;destruct(Old k K)as(a&b&Size&P&L);exists a,b;split;[exact Size|].
unfold Ypl in*;rewrite !Keep by(rewrite Yo by lia;lia);auto.
Qed.
End QaV5.
Module QaV6.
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
Import QN QT QU Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo QaM QaB Ql4 Qgv QaJ1 Q3t QgJ Qbc QaO QhI QaH QaV4.
Lemma YchQ {F}(s t:state 64 F)arr p len prev curr j:Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->w2n prev<=w2n curr<=len ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->YchM(memory s)arr p len(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->evaluate(Ybxw,s)=(None,t) ->YchM(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old Open E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold Ybxw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8p s k ltac:(lia)I)in E.
rewrite J;apply(YchN s t(strlit "i") "o" "prev" arr p k curr prev len);try assumption;try lia;apply Open;lia.
Qed.
Theorem YchR {F}(s t:state 64 F)arr p len first prev j:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->YchM(memory s)arr p(w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->evaluate(split_row,s)=(None,t) ->YchM(memory t)arr p(w2n len)j/\exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len/\memory t(arr+n2w(16*j))%w=Word(p+curr)%w.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old Open E;rewrite Yby0 in E.
destruct(YdV _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yx1 _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaT.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya1 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc8m b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L) (K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya1 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(YchQ b z arr p(w2n len)prev curr j(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O(K(strlit "prev")_ ltac:(discriminate)Pr)Range Limit ltac:(lia)Old Open Maybe)as Prior.
assert(Kept:forall key w,QaO.framed key Ybxw=true ->Ya b key w ->Ya z key w)by(intros key w Test V;unfold Ya;rewrite(QaO.Ybf _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya1 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yvc z(strlit "arr")(strlit "i")arr(n2w j)16(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbS _ _ _ _ _ _ Addr(Y4M z "p" "o" p curr Pz Oz)Ptr)as(_&Written&Frame).
destruct(Ya1 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(YcZ _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(YcZ _ _ _ _ Inc)as(iv&_& ->);split.
- intros k B;destruct(Prior k B)as(a&d&Range0&Pk&Lk);exists a,d;split;[exact Range0|].
unfold YgW in Frame;rewrite word_mul_n2w in Frame.
change(memory y(arr+n2w(16*k))%w=Word(p+n2w a)%w/\memory y(Ypl arr k)=Word(n2w(d-a))).
split;rewrite Frame;try assumption;intro Eq;apply(f_equal w2n)in Eq;unfold Ypl in Eq;rewrite !Yo in Eq by lia;lia.
- exists curr;split;[apply Ycw;[discriminate|apply Yat;[discriminate|apply YaT]]|split;[lia|]].
unfold YgW in Written;rewrite word_mul_n2w in Written;replace(16*j)with(j*16)by lia;exact Written.
Qed.
End QaV6.
Module QaV7.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QdM Qgv Q3t QaO QaV4 QaJ3 QaV6 QdB.
Theorem YchS {F} arr p len first n:forall(s t:state 64 F)j prev,code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->YchM(memory s)arr p(w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->evaluate(While YV4 split_row,s)=(None,t) ->YchM(memory t)arr p(w2n len)(n-1) /\exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len) /\(0<n ->memory t(arr+n2w(16*(n-1)))%w=Word(p+last)%w).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old Open E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc8s s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(YchR(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Open Row)as(Sizes&last&Prev&Last&OpenNext).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaO.framed key split_row=true ->Ya s key w ->Ya u key w)by(intros key w Good V;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhZ(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C) (K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)ltac:(intros _;replace(j+1-1)with j by lia;exact OpenNext)E).
Qed.
End QaV7.
Module QaV8.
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
Import Qam QN QT QU Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo QdM QaM Qgv Q3t Qbc QaO QaV4 Qam Qa1 QaV7 QaJ4 QaGP Qaz.
Theorem YchT {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ybxu,s)=(Some(panSem.Return ret),t) ->ret=Yc8u arr n/\YchM(memory t)arr p(w2n len)n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite Yby7 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(Qaz.YdE(While YV4 split_row)_ _ _ _(fun st fin r X=>YfQ(While YV4 split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(YchS arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaT)ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)ltac:(lia)Loop)as(Sizes&last&Prev&Bound&Open).
assert(Ku:forall key w,QaO.framed key(While YV4 split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcY _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybl _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Yby6 evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(YchM(memory y)arr p(w2n len)n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
rewrite Eq;apply(YchN u y(strlit "count") "len" "prev" arr p k len last(w2n len));try assumption;try lia;try(apply Open;lia).
Qed.
End QaV8.
Module QaV9.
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
Import QN QT QU QaD QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import Q5y QaGQ Q3S QaJ6 QaJ4 Qae Qbc QaS ProtectedGlobal Qa1 Q3t.
Import ast.
Import QaV8 QaV4.
Theorem YchU {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->evaluate(Ybxl,s)=(Some(panSem.Return ret),t) ->ret=Yc8u hp n/\YchM(memory t)hp p(w2n len)n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yac hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yac hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(YchT b fin hp p len first n ret C(YaT _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yac hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YvL F(strlit "heap_ptr")4)Ybxu eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YchV {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YbyB,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=Yc8u hp n/\YchM(memory t)hp p(w2n len)n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaE(Yc8x YbyB)Ybxh _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YYy s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One Ybxi Ybxj _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaE(Yc8x Ybxj) (Dec(strlit "count")One Yc8y Ybxk)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YYy b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaT.
cbn[Yc8y loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaE(Yc8x Ybxk)Ybxl _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YYy c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YchU c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaT)Small Cap Alloc).
Qed.
Theorem YchW {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=Yc8u arr n/\n<1073741824/\YchM(memory t)arr p(w2n len)n/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq YbyA YbyB,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn YbyA s)in E;change YbyA with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YbyB,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YbyB,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(YchV s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
End QaV9.
Module QaVA.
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
Import QN QT QU QQ Qbb Qax Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo QaGU Q4L QaJ7 Qfh Q5y QaGQ QaS QJ Qae QaJ4 QaV9 QaV4.
Lemma YchX a b n m:n<1073741824 ->m<1073741824 ->Yc8u a n=Yc8u b m ->a=b/\n=m.
Proof. intros N M E;unfold Yc8u in E;injection E as A B;rewrite !N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);auto. Qed.
Theorem YchY {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n YG<=w2n p ->w2n p+w2n hi+8<=w2n hp ->evaluate(YbyU,s)=(Some(panSem.Return out),t) ->exists arr n(b last:state 64 F),n<1073741824/\(Ycfb b arr hp n/\YchM(memory b)arr(p+lo)%w(w2n hi-w2n lo)n) /\(0<n ->arr=hp) /\ YaK(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Yc8u arr n) /\ (forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\ (forall start,mapped start ->reached QG.entry_call start YbyU s ->8<=w2n hp ->Ybxr s b hp) /\ evaluate(Yc91,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc92;Yc93;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc92 Yc93 loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc94 _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n lo)at 1;apply Yo;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ycfc en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B ltac:(lia)ltac:(lia)Call)as(arr&n&Ans&Small&Sizes&Where&Heap)end.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YchW en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr2&n2&Ans2&Sm2&Spans&_)end.
destruct(YchX _ _ _ _ Small Sm2(eq_trans(eq_sym Ans)Ans2))as[<- <-];subst val;rewrite(proj1 WORD_ADD_0),Size in Spans.
lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact(conj Sizes Spans)|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YI _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start Ybxg st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);exact(YbyD start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End QaVA.
Module QaVB.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo QaUy QaGU QaLG Qae QaV4 QaVA QaV5.
Theorem YchZ {F}(s t:state 64 F)pl hp base lo wd bal len out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->w2n YG<=w2n base ->w2n base+w2n wd+8<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->evaluate(YbyU,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\exists arr n top,memory t(pl+n2w 32)%w=Word arr/\memory t(pl+n2w 40)%w=Word(n2w n) /\ n<1073741824/\(0<n ->arr=hp) /\Yn t top/\w2n arr+16*n<=w2n top<=w2n Yy/\YchM(memory t)arr(base+lo)%w(w2n wd-w2n lo)n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(YchY s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)as(arr&n&b&last&Small& (Values&Spans) &Where& (top&Htop&Span) &Tx&Local&Mb&_&Body&Mem&Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
destruct(Ycgw b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia)Values Body)as(u&Ptr&Cnt&V&Pub&Lu&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
destruct(YcIa u last pl len bal wd out C(Inherit(strlit "pl")pl ltac:(discriminate)P)(Inherit(strlit "len")len ltac:(discriminate)L) (Inherit(strlit "o_bal")bal ltac:(discriminate)B)(Inherit(strlit "o_wd")wd ltac:(discriminate)W)Dim End)as(Out&G&_&_&Keep).
split;[exact Out|exists arr,n,top;rewrite<-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite Yo by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite Yo by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold Yn;rewrite<-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(YchP b last arr(base+lo)%w(w2n wd-w2n lo)n ltac:(pose proof(w2n_lt top);lia));[|exact Spans].
intros a A Z;rewrite Keep;[apply Pub;intro Eq;subst a;rewrite Yo in A by lia;specialize(Sep ltac:(lia));lia|right;specialize(Sep ltac:(lia));lia].
Qed.
End QaVB.
Module QaVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QaH Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaJA QaD QQ QaLI Qae Qad Q3S QaGU QG.
Import lemmas.
Import QgJ Qan QaLJ QaV5 QaVB.
Definition Ycha {F}(s:state 64 F)arr n(pl:word 64):=forall j,j<n ->exists ptr len,memory s(arr+n2w(16*j))%w=Word ptr/\memory s(Ypl arr j)=Word len/\ w2n YG<=w2n ptr/\w2n ptr+w2n len+8<=w2n pl.
Definition YLp {F}(s:state 64 F)pl(hp:word 64):=w2n pl+136<=w2n hp/\exists arr n,memory s(pl+n2w 32)%w=Word arr/\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp/\Ycha s arr n pl.
Lemma Y0A {F}(s t:state 64 F)pl hp next:YLp s pl hp ->w2n hp<=w2n next -> (forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YLp t pl next.
Proof.
intros(Room&arr&n&P&L&Bound&After&Size&V)Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
intros j J;destruct(V j J)as(ptr&len&A&B&Good);exists ptr,len;specialize(After ltac:(lia));unfold Ypl in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);exact(conj A(conj B Good)).
Qed.
Definition Ychb {F}(t:state 64 F)pl out:=exists top,Yn t top/\w2n top<=w2n Yy/\out=ValWord pl/\YLp t pl top.
Theorem Ychc {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9F s ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->evaluate(Yc9F,s)=(Some(panSem.Return out),t) ->Ychb t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(YaE YcIf _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YYy s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcY _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcY _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybl _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybl _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbS b z _ _ _ _(Ybh b _ _(n2w 24)Pb)V Count)as(_&Written&_).
assert(R:reached QG.entry_call start YbyU z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(YchZ z t pl hp base lo wd bal len out(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C ltac:(lia)Run)as(Out&arr&n&top&Pa&Nn&Bound&Where&Ht&Span&Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(YcIc(w2n hp)z t _(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(exists hp;split;[unfold Yn;rewrite Gz,Gb;exact H|lia])Run Logic.I)as(fin&Hf&FitF).
unfold Yn in Ht;rewrite Ht in Hf;injection Hf as<-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
assert(Start:w2n(base+lo)%w=w2n base+w2n lo)by(rewrite<-(n2w_w2n lo)at 1;apply Yo;pose proof(w2n_lt pl);lia).
intros j J;destruct(YchO t arr(base+lo)%w(w2n wd-w2n lo)n j pl Values J ltac:(rewrite Start;lia))as(ptr&bytes&PtrCell&LenCell&Bounds).
exists ptr,bytes;split;[exact PtrCell|split;[exact LenCell|]];rewrite Start in Bounds;lia.
Qed.
End QaVC.
Module QaVD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QaH Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaJA QaD QQ QaLI Qae Qad Q3S QaGU QG.
Import lemmas.
Import QgJ Qan QaLJ QaV0 QhJ QaVC.
Definition Ychd(mem:word 64->word_lab 64)arr hp n:=forall j,j<n ->exists ptr len,mem(arr+n2w(16*j))%w=Word ptr/\mem(Ypl arr j)=Word len/\Qf8.YmE hp ptr len.
Record payload_row_evidence(mem:word 64->word_lab 64)arr hp n(pl:word 64) :Prop:= {
payload_row_values:>Ychd mem arr hp n;payload_row_bounds:forall j,j<n ->exists ptr len,mem(arr+n2w(16*j))%w=Word ptr/\mem(Ypl arr j)=Word len/\w2n YG<=w2n ptr/\w2n ptr+w2n len+8<=w2n pl }.
Definition Yche {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp/\exists arr n,memory s(pl+n2w 32)%w=Word arr/\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp/\payload_row_evidence(memory s)arr hp n pl.
Lemma Ychf {F}(s t:state 64 F)pl hp next:Yche s pl hp ->w2n hp<=w2n next -> (forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yche t pl next.
Proof.
intros(Room&arr&n&P&L&Bound&After&Size&V)Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
destruct V as[V Ranges];constructor.
2:{ intros j J;destruct(Ranges j J)as(ptr&len&A&B&Good);exists ptr,len;specialize(After ltac:(lia));unfold Ypl in*;rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);auto. }
intros j J;destruct(V j J)as(ptr&len&A&B&Good);exists ptr,len;specialize(After ltac:(lia));unfold Ypl in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);exact(conj A(conj B(Ycfd hp next ptr len Grow Good))).
Qed.
Definition Ychg {F}(t:state 64 F)pl out:=exists top,Yn t top/\w2n top<=w2n Yy/\out=ValWord pl/\Yche t pl top.
Theorem Ychh {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start Yc9F s ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->evaluate(Yc9F,s)=(Some(panSem.Return out),t) ->Ychg t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(YaE YcIf _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YYy s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(YcY _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(YcY _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybl _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybl _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbS b z _ _ _ _(Ybh b _ _(n2w 24)Pb)V Count)as(_&Written&_).
assert(R:reached QG.entry_call start YbyU z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(Ycgy z t pl hp base lo wd bal len out(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C ltac:(lia)Run)as(Out&arr&n&top&Pa&Nn&Bound&Where&Ht&Span&Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(YcIc(w2n hp)z t _(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))ltac:(exists hp;split;[unfold Yn;rewrite Gz,Gb;exact H|lia])Run Logic.I)as(fin&Hf&FitF).
unfold Yn in Ht;rewrite Ht in Hf;injection Hf as<-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
constructor.
2:{ destruct(Ychc start s t hp pl base extra lo wd bal len out Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E)as(top2&H2&_&_&_&arr2&n2&P2&N2&B2&_&_&Ranges).
rewrite Pa in P2;injection P2 as<-;rewrite Nn in N2;injection N2 as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);subst n2;exact Ranges. }
intros j J;destruct(Values j J)as(ptr&vl&A0&L0&V0);exists ptr,vl;exact(conj A0(conj L0(Ycfd hp top ptr vl Grow V0))).
Qed.
End QaVD.
Module QaVE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qax QaN Qgv QaM Qbc Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 QJ QaJA QaD QQ QaLE Qae Qad Q3S QG.
Import lemmas.
Import QaLK QeC QaLL QaVD Qan.
Definition Ychi keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->YcIh s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->Ychg t pl out.
Lemma Ychj:Ychi Yc9D Yc9E.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(YcIi s Yc9D Vars)as Ready.
destruct(YcIV start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ychh start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Bound Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap Run);apply T,Ready;cbn;auto.
Qed.
Lemma Ychk keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->Ychi(key::keys)p ->Ychi keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yx1 _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcIh b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaT|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaT|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Low Bound Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap New Tail).
Qed.
Theorem Ychl:Ychi[]YcIm.
Proof.
do 4(apply Ychk;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
apply(Ychj F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn[Yc9D List.In]in*;tauto.
Qed.
Lemma Ychm a e p:Ychi[]p ->Ychi[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap _ E.
destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Bound Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Ychn:Ychi[]YcIs.
Proof. apply Ychm,Ychm,Ychl. Qed.
Theorem Ycho {F}(start s t:state 64 F)hp scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcIp s ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n base ->w2n base+w2n len+8<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YcIp,s)=(Some(panSem.Return out),t) ->Ychg t hp out.
Proof.
intros Ms M Site H Hi Low Bound Sc Fit P L Cap E.
destruct(YaE YcIq YcIr _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YYy s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcIr s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(Yao7 _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yac hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcIs b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Ychn F start b last top scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact Bound|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaT|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End QaVE.
Module QaVF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaN Qgv QaM Qdc QaH Qbc Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLL QaLM QaGb QMc QaGx Qac Qa2 ProtectedGlobal.
Import QaLN QaVE QaVD Qan.
Theorem Ychp {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YYi s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n YG<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->extra.OPT_MMAP(eval s)Ybyl=Some[ValWord raw;ValWord n] ->evaluate(YYi,s)=(Some(panSem.Return ret),t) ->exists u last hp,reached QG.entry_call start Ybyn u/\evaluate(Ybyn,u)=(Some(panSem.Return ret),last) /\ memory t=memory last/\globals t=globals last/\Yn u hp/\w2n hp<=w2n Yy/\Ya u(strlit "si")si/\ FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl/\Yche u pl hp/\ (forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIy _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIw pl)+32=w2n pl)by(apply YcIx;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ycho start entry z pl scratch raw n val M Ms Visit H Hi Raw FitRaw Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybh inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6)YcIp eq_refl entry z _(proj1 Ms)Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold Yn;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold Ya;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(Ychf z u pl hp hp Layout ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n)in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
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
Import QN QT QU QaN Qdc Qbc Qam QJ QQ QaX QG Qae Qad QaLM QaLN QaGb QaGx QaGv QaS QaGm Qdd Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ychq {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YYi s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n YG<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->extra.OPT_MMAP(eval s)Ybyl=Some[ValWord raw;ValWord n] ->evaluate(YYi,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=panSem.Word pl/\Yche t pl fin.
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E.
destruct(Ychp start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap Raw FitRaw A E)as(u&last&hp&At&Run&Mem&Gl&Hu&Bound&Siu&Su&Word&Layout&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Floor:YaK(w2n hp)(globals last)).
{ exact(Yql _(Ytj(w2n hp))_(decoder_heap_sound(w2n hp))Ybyn ltac:(vm_compute;reflexivity)u last _ Mu ltac:(exists hp;split;[exact Hu|lia])Run Logic.I). }
destruct Floor as(fin&Hfin&Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(Ybzy F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1 Layout)as PlRoom.
exists fin;split;[unfold Yn;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(Yc03 start u last si ret At Siu Run)|].
split;[rewrite Mem,Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(Ychf u t pl hp fin Layout ltac:(lia)).
intros a Above Fit;rewrite Mem;apply Keep;[lia|exact Fit|right;lia].
Qed.
End QaVF.
Module QaVG.
Import QaGb QaIo.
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
Import QN QT QU Qaa QaN Qdc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae QaHF QaL8 QaHb QaHE QaJC QaVF QaVD Qaa Qan.
Theorem Ychr {F}(start s t:state 64 F)scratch si p len(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc11 s ->Yn s si ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n YG<=w2n p ->w2n limit<=w2n si ->w2n si<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->evaluate(Yc11,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=Word(Yac si(n2w 96)) /\Yche t(Yac si(n2w 96))fin.
Proof.
intros M Site H Sc Gap Low Lim Hi P L Fit Cap E.
destruct(Yc12 start s t scratch p len si limit ret M Site Sc H P L Fit E)as(u&R1&E1&G1&P1&L1&Fit1).
destruct(YcIK start u t scratch(p+n2w 2)%w(len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn;rewrite G1;exact H)P1 L1 Gap Hi Fit1 E1)as(a&t2&wit&R2&E2&D2&G2&Pa&O&W&Fit2).
destruct(Yc2v start a t2 scratch(p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn;rewrite G2,G1;exact H)Pa O W Gap Hi E2)as(b&t3&R3&E3&D3&G3&Room&Top&Sib&Np&NL).
destruct(Yc10 start b t3 si((p+n2w 2)+n2w 16)%w(wit-n2w 16)%w ret R3 Sib Np NL E3)as(o&t4&lo&vh&rq&R4&E4&D4&G4&Sio&Npo&NLo&Lo&Vh&Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(Yc9K start o t4 scratch lo vh rq(wit-n2w 16)%w ret M R4 So ltac:(pose proof(w2n_lt si);lia)Lo Vh Rq NLo E4)as(c&R5&E5&L5&G5&A&B&C).
assert(K:forall k w,Ya o k w ->Ya c k w)by(intros k w;unfold Ya;rewrite L5;auto).
set(pl:=Yac si(n2w 96))in*.
set(np:=((p+n2w 2)+n2w 16)%w)in*;set(raw:=(np+lo)%w);set(bytes:=(vh-lo)%w).
assert(Wnp:w2n np=w2n p+18).
{ unfold np;rewrite !Yo;change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia. }
assert(Wraw:w2n raw=w2n np+w2n lo).
{ unfold raw;rewrite<-(n2w_w2n lo)at 1;apply Yo;pose proof(w2n_lt limit);lia. }
assert(Wlen:w2n bytes=w2n vh-w2n lo)by(unfold bytes;rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(Args:extra.OPT_MMAP(eval c)Ybyl=Some[ValWord raw;ValWord bytes]).
{ cbn[Ybyl extra.OPT_MMAP loc eval];rewrite(K _ _ Npo),(K _ _ Lo),(K _ _ Vh);unfold raw,bytes;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ychq start c t4 si pl scratch raw bytes ret M R5(K _ _ Sio)ltac:(unfold Yn;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite G5;exact So)Gap Room Top ltac:(lia)ltac:(lia)ltac:(lia)Args E5)as(fin&Hp&CapF&Out&Ptr&Layout).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;assert(Mem:memory t=memory t4)by exact(f_equal fst Final).
exists fin;split;[unfold Yn;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|split;[exact CapF|split;[exact Out|split;[rewrite Mem;exact Ptr|]]]].
apply(Ychf t4 t pl fin fin Layout(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End QaVG.
Module QaVH.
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
Import QN QT QU QaN Qdc Qbc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD QMc Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGi QfZ Qa01 QaH3 QMc Qw4 QaLS QaVG QaVD Qan.
Theorem Ychs input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start Y1p s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YG<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Y1p,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=Word(Yac si(n2w 96)) /\Yche t(Yac si(n2w 96))fin.
Proof.
intros M R Hp Sc Low Frontier Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz5 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YcJ7 _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ychr start en end_ scratch si base(n2w(LENGTH input))si ret M EndR Hnew(eq_trans Snew Sc)ltac:(lia)Frontier(N.le_refl _)Limit eq_refl eq_refl ltac:(unfold YAE in Space;lia)ltac:(change(w2n Yy)with 2952790016 in Limit;lia)Run)as(fin&HpFin&Bound&Out&Obj&Layout)end.
exists fin;split;[change(Yn last fin);unfold Yn;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
assert(W:memory last=memory end_)by exact(f_equal fst Mem).
split;[exact Bound|split;[exact Out|split;[change(memory last si=Word(Yac si(n2w 96)));rewrite W;exact Obj|]]].
apply(Ychf end_ last(Yac si(n2w 96))fin fin Layout(N.le_refl _));intros;rewrite W;reflexivity.
Qed.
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
Import QN QT QU QaN Qdc Qbc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD QMc Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGi QfZ Qa01 QaH3 QMc Qw4 QaLS QaH6 Qa39 QaF2 Qkj Qlv QrZ.
Theorem Ycht input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YG<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\(memory t si=Word(Yac si(n2w 96)) /\Yche t(Yac si(n2w 96))fin).
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Yacm Y1p s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start Y1p a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Ychs input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc0W s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0W s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Ychu input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YG<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\Ya t(strlit "si")si/\(memory t si=Word(Yac si(n2w 96)) /\Yche t(Yac si(n2w 96))fin).
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(Ycht input start en u base scratch rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin&Hz&Bound&Eq&Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaT|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
End QaVH.
Module QaVI.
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
Import QT QN Qae QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlJ Qav Qc4 QaS ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbq Qas QxO Qbo QG QdV Qan Qfm QaKq QaTw QaHB.
Example input_key_checks:List.forallb(YaG decode_mark YHG)(functions guestAst)=true/\ List.forallb(YaG decode_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ychv {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site decode_mark YHG a=true ->decode_mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaS _ _(proj1 input_key_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Ychw {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call start p u ->exists out,w2n YG<=w2n out/\FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaK(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ychv Ygu _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(Ychv Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ychv YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ychv mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Ychv YDX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHY d e hp(proj1 Md)Ptr Hi Mpt)as(out&HpOut&Stable).
destruct(Stable decode_mark(proj2 input_key_checks)p u T5 Mark)as(Val&Span).
destruct(Ycfr c d _ Mc(Ybwq entry a b c M0 Base Mem Sha Sponge)SSZ)as(cur&Cursor&Bound&_).
unfold Yn in Cursor;rewrite Ptr in Cursor;injection Cursor as<-.
exists out;split;[lia|split;[|exact(conj Val Span)]].
unfold YcG;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaj _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QaVI.
Module QaVJ.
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
Import QN QT QU QaN QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaHC QaHD QaHB QaHA Qah Qaw Qv3 Qpq QvI Qbo.
Local Opaque guestAst evaluate_decls.
Import QaVH QaVI QdV QaVD Qan.
Theorem Ychx input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base key fin,Yn s base/\FLOOKUP(globals(YcG(set_clock k s0)))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n base/\Yn t fin/\w2n fin<=w2n Yy/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\memory t si=Word(Yac si(n2w 96)) /\Yche t(Yac si(n2w 96))fin.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrE _ _ _ D))).
destruct(Ychw start s YgX M Base eq_refl At)as(key&Above&Startup&_&high&Hp1&Span).
unfold Yn in Hp;rewrite Hp in Hp1;injection Hp1 as<-.
destruct(Ychu input start s t base scratch M At Hp Sc Low ltac:(lia)Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run)as(fin&Ht&Hcap&Si&Obj&Layout).
exists base,key,fin;cbn zeta;split;[exact Hp|split;[exact Startup|split;[exact Above|split;[lia|split;[exact Ht|split;[exact Hcap|exact(conj Si(conj Obj Layout))]]]]]].
Qed.
End QaVJ.
Module QaVK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo Qbg Qgh QaI1.
Example setup_excluded_callers:forallb(YaG Yd7 outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ychy(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->Yd7 p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached Yom c p u.
Lemma Ychz a b:Yd7(Seq a b)=false ->excludes_site Yd7 outside_array_callers a=true ->Ychy b ->Ychy(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaS _ _ setup_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yci0 k sh e b:Ychy b ->Ychy(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yci1 k sh args b:Yd7(DecCall k sh(strlit "alloc")args b)=false ->Ychy b ->Ychy(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ setup_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yci2:Ychy(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ setup_excluded_callers YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem Yci3:Ychy(Yh guestFn_main).
Proof. repeat first[exact Yci2|apply Ychz;[reflexivity|reflexivity|]|apply Yci1;[reflexivity|]|apply Yci0]. Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Import QfC QaS Qac QaP QU.
Import asm.
Import Qw4 QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo QaHf QaHi Qgh QaHg QaHh.
Lemma Yci4 {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaK low(globals c) ->reached Yom c p u ->Yd7 p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Yom c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1l t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Yom in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaS _ _ setup_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Yom c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YJ _ _ C _ _ Here).
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaS _ _ setup_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaT|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QaVK.
Module QaVL.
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
Import QN QT QU QaN Qdc Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh Qav Qkj Qw4 Qbo QbE Qbg QaHI QaVK.
Definition Yci5(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->Yd7 p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma Yci6:Yci5 attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma Yci7 k sh e q:k<>strlit "si" ->Yci5 q ->Yci5(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma Yci8 q rest:Yd7(Seq q rest)=false ->excludes_site Yd7 outside_array_callers rest=true ->Yci5 q ->Yci5(Seq q rest).
Proof.
intros Off Ex Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaS _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma Yci9 {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Yci5 child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->Yd7 p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma YciA dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Yci5 child ->excludes_site Yd7 outside_array_callers handler=true ->Yci5(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Yci9;eassumption|pose proof(YaS _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma YciB key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->Yci5 child ->Yd7(DecCall key sh f[loc "si"]q)=false ->excludes_site Yd7 outside_array_callers q=true ->Yci5(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Yci9;eassumption|pose proof(YaS _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma YciC:Yci5(Yh guestFn_attempt_l1).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact Yci6|reflexivity].
Qed.
Lemma YciD:Yci5(Yh guestFn_attempt_l2).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact YciC|reflexivity].
Qed.
Lemma YciE:Yci5(Yh guestFn_attempt_l3).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact YciD|reflexivity].
Qed.
Lemma YciF:Yci5(Yh guestFn_attempt_l4).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact YciE|reflexivity].
Qed.
Lemma YciG:Yci5(Yh guestFn_attempt_l5).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact YciF|reflexivity].
Qed.
Lemma YciH:Yci5(Yh guestFn_attempt_l6).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact YciG|reflexivity].
Qed.
Lemma YciI:Yci5(Yh guestFn_attempt_l7).
Proof.
apply Yci7;[discriminate|].
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact YciH|reflexivity].
Qed.
Lemma YciJ:Yci5(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply Yci7;[discriminate|]).
apply Yci8;[reflexivity|reflexivity|].
eapply YciA with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact YciI|reflexivity].
Qed.
Lemma YciK:Yci5 Ya1l.
Proof.
eapply YciB with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One); [vm_compute;reflexivity|exact YciJ|reflexivity|reflexivity].
Qed.
End QaVL.
Module QaVM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGW QaIU QaGZ QN QT QU Qaa Qdc Qbf QaY Qa00 Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YciL:prog 64:=discard "ssz_check_offsets" [Var Global(strlit "ssz_offs");Const(n2w 3);Const(n2w 12);loc "wlen"].
Lemma YciM {F}(s t:state 64 F)scratch len:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "wlen")len ->evaluate(YciL,s)=(None,t) ->exists w1 w2,memory t scratch=panSem.Word(n2w 12) /\ memory t(scratch+n2w 8)%w=panSem.Word w1/\ memory t(scratch+n2w 16)%w=panSem.Word w2/\ 12<=w2n w1/\w2n w1<=w2n w2/\w2n w2<=w2n len/\ locals t=locals s/\globals t=globals s.
Proof.
intros C Sc Len Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Sc,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look; [injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ybya entry u scratch(n2w 12)(n2w 3)val C eq_refl eq_refl eq_refl ltac:(discriminate)Call)as First.
destruct(Yc6O entry u scratch(n2w 12)len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(w0&w1&W0&W1&FirstOrder).
destruct(Yc6O entry u scratch(n2w 12)len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(a&w2&A&W2&NextOrder).
destruct(Ybyi entry u scratch(n2w 12)len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(b&B&Last).
change(memory s scratch=panSem.Word(n2w 12))in First.
change(memory s(scratch+n2w 0)%w=panSem.Word w0)in W0.
rewrite(proj1 WORD_ADD_0),First in W0;injection W0 as<-.
change(memory s(scratch+n2w 8)%w=panSem.Word w1)in W1.
change(memory s(scratch+n2w 8)%w=panSem.Word a)in A.
rewrite W1 in A;injection A as<-.
change(memory s(scratch+n2w 16)%w=panSem.Word w2)in W2.
change(memory s(scratch+n2w 16)%w=panSem.Word b)in B.
rewrite W2 in B;injection B as<-.
pose proof(YdA _(Yb2 4)offsets eq_refl entry u _ C Call)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory u=memory s)in Mem.
pose proof(f_equal snd Frame)as G;change(globals u=globals s)in G.
exists w1,w2;cbn[memory globals locals set_locals];rewrite Mem.
exact(conj First(conj W1(conj W2(conj FirstOrder(conj NextOrder(conj(proj2 Last)(conj eq_refl G))))))).
Qed.
Lemma YciN(base width start stop:word 64)lo hi:lo<=w2n base ->w2n base+w2n width<=hi ->hi<dimword 64 ->w2n start<=w2n stop ->w2n stop<=w2n width ->lo<=w2n(base+start)%w/\w2n(base+start)%w+w2n(stop-start)%w<=hi.
Proof.
intros L H Fit Order Bound.
assert(Sum:w2n(base+start)%w=w2n base+w2n start).
{ rewrite<-(n2w_w2n start)at 1;apply Yo;lia. }
rewrite Sum,word_sub_w2n by(apply WORD_LS;exact Order);lia.
Qed.
End QaVM.
Module QaVN.
Import Base.
Import words.
Import extra.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaVM QaGv Qdb QN QT QU Qbc QaZ Qa1 QaD Qc8 QZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YciO:=match find_binding(strlit "st0")Ybzz with|Some p=>p|None=>panLang.Skip end.
Definition YciP(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op asm.Add[Var Global(strlit "ssz_offs");Const(n2w off)].
Definition YciQ:prog 64:=Dec(strlit "w0")One(panLang.Load One(YciP 0)) (Dec(strlit "w1")One(panLang.Load One(YciP 8)) (Dec(strlit "w2")One(panLang.Load One(YciP 16))YciO)).
Definition YciR:=Seq YciL YciQ.
Local Lemma YciS {F}(s:state 64 F)scratch off v w:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->memory s(scratch+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(YciP off))=Some v ->v=ValWord w.
Proof.
intros Sc Cell Run.
assert(A:eval s(YciP off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YciP;destruct(N.eqb_spec off 0)as[->|NZ].
- cbn[eval];rewrite Sc,(proj1 WORD_ADD_0);reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite Sc.
change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yhi _ _ _ Run)as(x& ->).
pose proof(Ym0 _ _ _ _ A Run)as E;rewrite Cell in E;injection E as<-;reflexivity.
Qed.
Theorem YciT {F}(s t:state 64 F)scratch len ret:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "wlen")len ->evaluate(YciR,s)=(Some(panSem.Return ret),t) ->exists w1 w2(entry final:state 64 F),Ya entry(strlit "w0")(n2w 12) /\Ya entry(strlit "w1")w1/\ Ya entry(strlit "w2")w2/\12<=w2n w1/\w2n w1<=w2n w2/\w2n w2<=w2n len/\ (forall key w,key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->Ya s key w ->Ya entry key w) /\ globals entry=globals s/\code entry=Yi/\ evaluate(YciO,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t/\ (forall root start,reached root start YciR s ->reached root start YciO entry).
Proof.
intros C Sc Len Run.
unfold YciR in Run.
destruct(YaE YciL _ _ _ _ eq_refl Run)as(u&Check&Read).
destruct(YciM s u scratch len C Sc Len Check)as(w1&w2&Z&A&B&L&M&R&Local&G).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
unfold YciQ in Read.
destruct(returned_decl _ _ _ _ _ _ _ Read)as(v0&u0&V0&Read0& ->).
rewrite<-(proj1 WORD_ADD_0 scratch)in Z.
pose proof(YciS u scratch 0 v0(n2w 12)Su Z V0)as ->.
set(enter0:=set_var(strlit "w0")(ValWord(n2w 12))u)in*.
destruct(returned_decl _ _ _ _ _ _ _ Read0)as(v1&u1&V1&Read1& ->).
pose proof(YciS enter0 scratch 8 v1 w1 Su A V1)as ->.
set(enter1:=set_var(strlit "w1")(ValWord w1)enter0)in*.
destruct(returned_decl _ _ _ _ _ _ _ Read1)as(v2&last&V2&Rest& ->).
pose proof(YciS enter1 scratch 16 v2 w2 Su B V2)as ->.
set(entry:=set_var(strlit "w2")(ValWord w2)enter1)in*.
exists w1,w2,entry,last.
split;[apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]|].
split;[apply Yat;[discriminate|apply YaT]|].
split;[apply YaT|].
split;[exact L|split;[exact M|split;[exact R|]]].
split.
{ intros key w W0 W1 W2 Old;apply Yat;[congruence|apply Yat;[congruence|]].
apply Yat;[congruence|unfold Ya;rewrite Local;exact Old]. }
split;[exact G|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C)|]].
split;[exact Rest|split;[reflexivity|split;[reflexivity|]]].
intros root start At.
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V2 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V1 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V0 eq_refl)].
eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Check)].
Qed.
End QaVN.
Module QaVO.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaVN QaVM QaGv QaGk QaGW QaGu QaD QaB9 QN QT QU Qbc Qdc QaY Qa1 QaO Qaz Qi2 QhO QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YciU:=match Ybzz with|Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq(While _(Seq(Store _(Op _ args))_))_))))=>args|_=>[]end.
Local Lemma YciV:Ybzz=Dec(strlit "wp")One(Op Add[loc "p";loc "o_wit"]) (Dec(strlit "wlen")One(Op Sub[loc "len";loc "o_wit"]) (Seq(If(Cmp Lower(loc "wlen")(Const(n2w 12)))(discard "ssz_fail"[Const(n2w 82)])panLang.Skip) (Dec(strlit "i")One(Const(n2w 0))(Seq(witness_scan YciU)YciR)))).
Proof. reflexivity. Qed.
Theorem YciW {F}(s t:state 64 F) (data bytes offset scratch hp:word 64)lo hi ret:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<=w2n hp ->lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<dimword 64 ->w2n offset<=w2n bytes ->Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->Ya s(strlit "o_wit")offset ->evaluate(Ybzz,s)=(Some(panSem.Return ret),t) ->exists wp wlen w1 w2(entry final:state 64 F),Ya entry(strlit "wp")wp/\Ya entry(strlit "wlen")wlen/\ Ya entry(strlit "w0")(n2w 12) /\Ya entry(strlit "w1")w1/\ Ya entry(strlit "w2")w2/\12<=w2n w1/\w2n w1<=w2n w2/\w2n w2<=w2n wlen/\ lo<=w2n wp/\w2n wp+w2n wlen<=hi/\ (forall key w,key<>strlit "wp" ->key<>strlit "wlen" ->key<>strlit "i" ->key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->Ya s key w ->Ya entry key w) /\ globals entry=globals s/\code entry=Yi/\ evaluate(YciO,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\globals final=globals t/\ (forall root start,reached root start Ybzz s ->reached root start YciO entry).
Proof.
intros C Sc Gap L R Fit Bound P Len Offset Run;rewrite YciV in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vp&up&VP&RP& ->).
pose proof VP as VPtr.
cbn[loc eval extra.OPT_MMAP]in VP;rewrite P,Offset in VP.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some vp)in VP.
rewrite(proj1 WORD_ADD_0)in VP;injection VP as<-.
set(p_entry:=set_var(strlit "wp")(ValWord(data+offset)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ RP)as(vl&ul&VL&RL& ->).
assert(P_Local:forall k w,k<>strlit "wp" ->Ya s k w ->Ya p_entry k w)by(intros k w Different W;apply Yat;[congruence|exact W]).
pose proof VL as VLen.
cbn[loc eval extra.OPT_MMAP]in VL.
rewrite(P_Local(strlit "len")bytes ltac:(discriminate)Len), (P_Local(strlit "o_wit")offset ltac:(discriminate)Offset)in VL.
change(Some(ValWord(bytes-offset)%w)=Some vl)in VL;injection VL as<-.
set(l_entry:=set_var(strlit "wlen")(ValWord(bytes-offset)%w)p_entry)in*.
destruct(YaE(If(Cmp Lower(loc "wlen")(Const(n2w 12))) (discard "ssz_fail"[Const(n2w 82)])panLang.Skip)_ l_entry ul ret eq_refl RL)as(checked&Guard&Scan).
pose proof Guard as Passed.
pose proof(YbyX l_entry checked _ _ C Guard)as Zero.
rewrite(YWN _ _ _ _ Zero),evaluate_eqn in Guard;injection Guard as<-.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(v&whole& [= <-] &LoopTail& ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))l_entry)in*.
assert(No:@YaMh F(fun _=>False)(witness_scan YciU)).
{ apply YaMi;intros x y w Bad.
exact(YuF(scratch_row YciU)eq_refl _ _ _ Bad). }
destruct(YdE _ _ _ _ _ No LoopTail)as(checked&Loop&Tail).
destruct(YbzF YciU 3 scratch hp 0 init checked Sc ltac:(apply YaT)ltac:(lia)ltac:(lia)Gap Loop)as(_&G).
assert(Frame:forall k w,k<>strlit "i" ->Ya l_entry k w ->Ya checked k w).
{ intros k w Ne W.
assert(Q:QaO.framed k(witness_scan YciU)=true).
{ change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity. }
unfold Ya;rewrite(QaO.Ybf k _ Q _ _ _ Loop Logic.I).
apply Yat;[congruence|exact W]. }
assert(Wp:Ya checked(strlit "wp")(data+offset)%w)by(apply Frame;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(Wl:Ya checked(strlit "wlen")(bytes-offset)%w)by(apply Frame;[discriminate|apply YaT]).
assert(ScG:FLOOKUP(globals checked)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
destruct(YciT checked whole scratch(bytes-offset)%w ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)ScG Wl Tail)as(w1&w2&entry&final&W0&W1&W2&E1&E2&E3&Keeps&G' &C' &Site&Mem&GEnd&Reaches).
exists(data+offset)%w,(bytes-offset)%w,w1,w2,entry,final.
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wp]|].
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wl]|].
split;[exact W0|split;[exact W1|split;[exact W2|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
destruct(YciN data bytes offset bytes lo hi L R Fit Bound(N.le_refl _))as(Left&Right).
split;[exact Left|split;[exact Right|]].
split.
{ intros k w WP WL I O0 O1 O2 W;apply Keeps;[exact O0|exact O1|exact O2|].
apply Frame;[exact I|apply Yat;[congruence|exact(P_Local k w WP W)]]. }
split;[exact(eq_trans G' G)|split;[exact C'|split;[exact Site|split;[exact Mem|split;[exact GEnd|]]]]].
intros root start At;apply Reaches.
rewrite YciV in At.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Loop)].
eapply reached_child;[|exact(dec_run(strlit "i")One(Const(n2w 0)) (Seq(witness_scan YciU)YciR)l_entry(ValWord(n2w 0))eq_refl eq_refl)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Passed)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ VLen eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ _ _ _ _ _ VPtr eq_refl)].
Qed.
End QaVO.
Module QaVP.
Import Base.
Import words.
Import lemmas.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax QU QZ QsY Qc8 QGj QT QN QcW QbJ QJ Qak Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YciX:=Yh guestFn_ws_storage_root_of.
Definition YCX:=Yh guestFn_ws_get_account_optional.
Definition YciY:exp 64:=Op Add[Var Local(strlit "a");Const(n2w 40)].
Definition YciZ:prog 64:=Seq(If(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1))) (panLang.Return(Var Global(strlit "empty_trie_root")))Skip) (panLang.Return(panLang.Load One YciY)).
Local Example storage_root_binding:YciX=DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]YciZ.
Proof. reflexivity. Qed.
Local Lemma Ycia {F}(s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[destruct(_<=?_)|];intro E;try discriminate E;congruence.
Qed.
Lemma Ycib {F}(s t:state 64 F)a out:Ya s(strlit "a")a ->evaluate(YciZ,s)=(Some(panSem.Return out),t) ->memory t=memory s/\ (a=n2w 1/\eval s(Var Global(strlit "empty_trie_root"))=Some out \/a<>n2w 1/\exists root,out=ValWord root/\Yj s a 40=panSem.Word root).
Proof.
intros Account E.
assert(G:eval s(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))=Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Account;reflexivity. }
unfold YciZ in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E.
destruct(bool_decide(a=n2w 1))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
destruct(evaluate(panLang.Return(Var Global(strlit "empty_trie_root")),s))as[[r|]u]eqn:R.
+rewrite E in R.
pose proof(f_equal(@memory _ _) (YbVU _ _ _ _ R))as Mem.
exact(conj Mem(or_introl(conj C(Ycia _ _ _ _ R)))).
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval s(Var Global(strlit "empty_trie_root")));try destruct(_<=?_);discriminate R.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
pose proof(Ycia _ _ _ _ E)as Value.
destruct(Yhi _ _ _ Value)as(root& ->).
destruct(Yb5F _ _ _ Value)as(addr&Addr&_&Word).
assert(At:eval s YciY=Some(ValWord(a+n2w 40)%w)).
{ unfold YciY;cbn[eval extra.OPT_MMAP];rewrite Account.
change(Some(ValWord(a+(n2w 40+n2w 0))%w)=Some(ValWord(a+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite At in Addr;injection Addr as<-.
split;[exact(f_equal(@memory _ _) (YbVU _ _ _ _ E))|right].
split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|].
exists root;exact(conj eq_refl Word).
Qed.
Local Transparent Yi.
Local Example optional_account_lookup:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YCX,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ycic {F}(s t:state 64 F)out:code s=Yi ->evaluate(YciX,s)=(Some(panSem.Return out),t) ->exists(entry done:state 64 F)a,Yl entry=Yl s/\ evaluate(YCX,entry)=(Some(panSem.Return(ValWord a)),done) /\ memory t=memory done/\ (a=n2w 1/\FLOOKUP(globals done)(strlit "empty_trie_root")=Some out \/a<>n2w 1/\exists root,out=ValWord root/\Yj done a 40=panSem.Word root).
Proof.
intros C E;rewrite storage_root_binding in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&body&ls&rt&val&done&last&Args&Look&Exec&Next& ->).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Exec))as(a& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C optional_account_lookup Look)as ->.
set(in_tail:=set_var(strlit "a")(ValWord a)(set_locals(locals s)done))in Next.
assert(A:Ya in_tail(strlit "a")a)by(unfold in_tail,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycib in_tail last a out A Next)as(Mem&Choice).
exists(set_locals ls(dec_clock s)),done,a;exact(conj eq_refl(conj Exec(conj Mem Choice))).
Qed.
End QaVP.
Module QaVQ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVP QBp QB9 QaMp QGj Qax QU QdA Qad Qak QbJ QfB QT QN Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Y0C present ptr len:panSem.v 64:=panSem.RStruct[ValWord present;ValWord ptr;ValWord len].
Definition Ycid:exp 64:=Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)).
Definition Ycie:prog 64:=Seq(If Ycid(panLang.Return(Const(n2w 1)))Skip)YcNn.
Local Example optional_account_binding:YCX=DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]Ycie.
Proof. reflexivity. Qed.
Local Lemma Ycif {F}(s t z:state 64 F)out args p ls rt rv:evaluate(YCX,s)=(Some(panSem.Return out),t) ->OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->lookup_code(code s)(strlit "ws_account_leaf")args=Some(p,(ls,rt)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->exists present ptr len,rv=Y0C present ptr len.
Proof.
intros Run Args Look Exec;rewrite optional_account_binding,evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Args,Look in Run;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Exec in Run.
destruct(_&&_)%bool eqn:Shape in Run;[|discriminate Run].
apply Bool.andb_true_iff in Shape as(Typed&_);apply bool_decide_spec in Typed.
destruct rv as[scalar|fields|tag fields];try discriminate Typed.
destruct fields as[|a[|b[|c[|d more]]]];try discriminate Typed.
cbn[shape_of]in Typed;injection Typed as X Y Z.
destruct(YfC a X)as(present& ->);destruct(YfC b Y)as(ptr& ->);destruct(YfC c Z)as(len& ->).
exists present,ptr,len;reflexivity.
Qed.
Local Lemma Ycig {F}(s t:state 64 F)present ptr len out:FLOOKUP(locals s)(strlit "leaf")=Some(Y0C present ptr len) ->evaluate(Ycie,s)=(Some(panSem.Return out),t) ->present=n2w 0/\out=ValWord(n2w 1) /\memory t=memory s \/present<>n2w 0/\evaluate(YcNn,s)=(Some(panSem.Return out),t).
Proof.
intros Leaf E.
assert(G:eval s Ycid=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold Ycid;cbn[eval];rewrite Leaf;reflexivity. }
unfold Ycie in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E;destruct(bool_decide(present=n2w 0))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;[|discriminate E].
injection E as<- <-;left;exact(conj C(conj eq_refl eq_refl)).
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact E].
Qed.
Local Transparent Yi.
Local Example account_leaf_lookup:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbVQ,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ycih {F}(s t:state 64 F)out:code s=Yi ->evaluate(YCX,s)=(Some(panSem.Return out),t) ->exists(entry done:state 64 F)present ptr len,Yl entry=Yl s/\ evaluate(YbVQ,entry)=(Some(panSem.Return(Y0C present ptr len)),done) /\ (present=n2w 0/\out=ValWord(n2w 1) /\memory t=memory done \/present<>n2w 0/\exists(cut last:state 64 F),FLOOKUP(locals cut)(strlit "leaf")=Some(Y0C present ptr len) /\ Yl cut=Yl done/\ evaluate(YcNn,cut)=(Some(panSem.Return out),last) /\memory t=memory last).
Proof.
intros C E;pose proof E as Run;rewrite optional_account_binding in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&body&ls&rt&val&done&last&Args&Look&Exec&Next& ->).
destruct(Ycif s _ done out args body ls rt val Run Args Look Exec)as(present&ptr&len& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C account_leaf_lookup Look)as ->.
set(cut:=set_var(strlit "leaf")(Y0C present ptr len)(set_locals(locals s)done))in Next.
assert(L:FLOOKUP(locals cut)(strlit "leaf")=Some(Y0C present ptr len))by(unfold cut;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycig cut last present ptr len out L Next)as[Missing|(Present&Rest)].
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;exact(conj eq_refl(conj Exec(or_introl Missing))).
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;split;[reflexivity|split;[exact Exec|right;split;[exact Present|]]].
exists cut,last;exact(conj L(conj eq_refl(conj Rest eq_refl))).
Qed.
Theorem Ycii {F}(s t:state 64 F)present ptr len out:code s=Yi ->FLOOKUP(locals s)(strlit "leaf")=Some(Y0C present ptr len) ->evaluate(YcNn,s)=(Some(panSem.Return out),t) ->exists(entry done:state 64 F)dst value,out=ValWord dst/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst) /\ globals entry=globals s|+ (strlit "heap_ptr",ValWord(Yac dst(n2w 56))) /\ memory entry=memory s/\code entry=Yi/\memaddrs entry=memaddrs s/\ (w2n dst<=w2n Yy ->w2n dst+56<=w2n(Yac dst(n2w 56))) /\ w2n(Yac dst(n2w 56))<=w2n Yy/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\Ya entry YKm dst/\ evaluate(decoder_body,entry)=(Some(panSem.Return value),done) /\memory t=memory done.
Proof.
intros C Leaf Bind;unfold YcNn in Bind.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(args&body&ls&rt&val&after&last&Args&Look&Alloc&Next& ->).
change(Some[ValWord(n2w 56:word 64)]=Some args)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocate_entry:=u)in Alloc end.
destruct(YdU allocate_entry after(n2w 56)val C eq_refl Alloc)as(dst&Hp&Room&Limit& -> &Mem&G).
set(at_call:=set_var(strlit "a")(ValWord dst)(set_locals(locals s)after))in Next.
assert(Ca:code at_call=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
assert(A:Ya at_call(strlit "a")dst)by(unfold at_call,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:FLOOKUP(locals at_call)(strlit "leaf")=Some(Y0C present ptr len))by(unfold at_call;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
unfold YcNm,YwC in Next.
destruct(Yre _ _ _ _ _ _ Next)as(vals&dec&env&sh&value&done&Vals&Lookup&Run&Return).
unfold decode_args in Vals;cbn[extra.OPT_MMAP eval]in Vals;rewrite L,A in Vals;change(Some[ValWord ptr;ValWord len;ValWord dst]=Some vals)in Vals;injection Vals as<-.
unfold lookup_code in Lookup;rewrite Ca,decoder_code in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
assert(Keep:Ya(set_locals(locals at_call)done)(strlit "a")dst)by exact A.
destruct(Ymd _ _(Var Local(strlit "a"))dst out Keep Return)as(-> & ->).
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in*end.
set(fields:=FEMPTY|+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len) |+ (YKm,ValWord dst)).
assert(Env:locals entry=fields)by reflexivity.
assert(P:Ya entry(strlit "p")ptr)by(unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry(strlit "n")len)by(unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(D:Ya entry YKm dst)by(unfold Ya;rewrite Env;unfold fields;rewrite FLOOKUP_UPDATE;reflexivity).
assert(Domain:memaddrs entry=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
exists entry,done,dst,value.
exact(conj eq_refl(conj Hp(conj G(conj Mem(conj Ca(conj Domain(conj Room(conj Limit(conj P(conj N(conj D(conj Run eq_refl)))))))))))).
Qed.
End QaVQ.
Module QaVR.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qf8 QyZ QaP QsY QaVQ QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycij lo hi off(ptr len:word 64):Prop:=off=160/\len=n2w 0 \/lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Definition YLf(lo hi:N)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YcdU kinds live;holds:=fun m=>forall n off,live n ->YTk(kinds n)=Some off ->Ycij lo hi off(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' Keep H n off In At.
rewrite(Keep(n+n2w off)%w),(Keep(n+n2w(off+8))%w).
- exact(H n off In At).
- exists n,off;exact(conj In(conj At(or_intror eq_refl))).
- exists n,off;exact(conj In(conj At(or_introl eq_refl))).
Defined.
Definition Ycik off:exp 64:=Op Add[Var Local(strlit "node");Const(n2w off)].
Definition Ycil off:=panLang.Load One(Ycik off).
Definition Ycim:exp 64:=panLang.RStruct[Const(n2w 1);Ycil 48;Ycil 56].
Definition Ycin:exp 64:=panLang.RStruct[Const(n2w 1);Ycil 160;Var Local(strlit "vl")].
Definition Ycio:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Definition Ycip:=Yh guestFn_trie_walk.
Local Lemma Yciq {F}(s:state 64 F)n off w:Ya s(strlit "node")n ->eval s(Ycil off)=Some(ValWord w) ->memory s(n+n2w off)%w=panSem.Word w.
Proof.
intros LocalNode Read;destruct(Yb5F _ _ _ Read)as(addr&Value&_&Word).
assert(A:eval s(Ycik off)=Some(ValWord(n+n2w off)%w)).
{ unfold Ycik;cbn[eval extra.OPT_MMAP];rewrite LocalNode.
change(Some(ValWord(n+(n2w off+n2w 0))%w)=Some(ValWord(n+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite A in Value;injection Value as<-;exact Word.
Qed.
Lemma Ycir {F}(s:state 64 F)lo hi kinds live n off ptr len:holds(YLf lo hi kinds live)(memory s) ->live n ->YTk(kinds n)=Some off ->Ya s(strlit "node")n ->eval s(Ycil off)=Some(ValWord ptr) ->eval s(Ycil(off+8))=Some(ValWord len) -> (off<>160 \/len<>n2w 0) ->lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros Own L At N Key Len Nonempty;pose proof(Own n off L At)as Span.
change(Ycij lo hi off(theWord(memory s(n+n2w off)%w)) (theWord(memory s(n+n2w(off+8))%w)))in Span.
rewrite(Yciq s n off ptr N Key),(Yciq s n(off+8)len N Len)in Span.
cbn[theWord]in Span.
destruct Span as[(Bad&Zero)|Fit];[tauto|exact Fit].
Qed.
Lemma Ycis {F}(s:state 64 F)x y present ptr len:eval s(panLang.RStruct[Const(n2w 1);x;y])=Some(Y0C present ptr len) ->present=n2w 1/\eval s x=Some(ValWord ptr) /\eval s y=Some(ValWord len).
Proof.
intro E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s x)as[a|]eqn:X;[|discriminate E].
destruct(eval s y)as[b|]eqn:Y;[|discriminate E].
change(Some(panSem.RStruct[ValWord(n2w 1);a;b])=Some(Y0C present ptr len))in E.
injection E as Tag P N;subst;repeat split;reflexivity.
Qed.
Theorem Ycit {F}(s:state 64 F)lo hi kinds live n present ptr len:holds(YLf lo hi kinds live)(memory s) ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->eval s Ycim=Some(Y0C present ptr len) ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N Read.
destruct(Ycis s(Ycil 48) (Ycil 56)present ptr len Read)as(Tag&Ptr&Len).
assert(Offset:YTk(kinds n)=Some 48)by(rewrite Kind;reflexivity).
assert(Nonempty:48<>160 \/len<>n2w 0)by(left;discriminate).
split;[exact Tag|].
exact(Ycir s lo hi kinds live n 48 ptr len Own L Offset N Ptr Len Nonempty).
Qed.
Theorem Yciu {F}(s:state 64 F)lo hi kinds live n present ptr len:holds(YLf lo hi kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "node")n ->eval s(Ycil 168)=eval s(Var Local(strlit "vl")) ->len<>n2w 0 ->eval s Ycin=Some(Y0C present ptr len) ->present=n2w 1/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N LenCell Nonzero Read.
destruct(Ycis s(Ycil 160) (Var Local(strlit "vl"))present ptr len Read)as(Tag&Ptr&Len).
assert(Offset:YTk(kinds n)=Some 160)by(rewrite Kind;reflexivity).
split;[exact Tag|].
exact(Ycir s lo hi kinds live n 160 ptr len Own L Offset N Ptr(eq_trans LenCell Len) (or_intror Nonzero)).
Qed.
End QaVR.
Module QaVS.
Import Base.
Import words.
Import extra.
Import panLang.
Import panSem panProps.
Import QJ Qbz QY.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint records_lexical_returns(p:prog 64):bool:=match p with|Seq x y|If _ x y=>records_lexical_returns x&&records_lexical_returns y|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>records_lexical_returns q|Skip|Assign _ _ _|Store _ _|panLang.Return _|Call(Some(None,None))_ _=>true|_=>false end.
Fixpoint lexical_returns(p:prog 64):list(exp 64):=match p with|Seq x y|If _ x y=>lexical_returns x++lexical_returns y|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>lexical_returns q|panLang.Return e=>[e] |_=>[]end.
Theorem Yciv {F}(p:prog 64)(s t:state 64 F)out:records_lexical_returns p=true ->evaluate(p,s)=(Some(panSem.Return out),t) ->exists e current,List.In e(lexical_returns p) /\ reached p s(panLang.Return e)current/\eval current e=Some out.
Proof.
revert t out;change(forall t out,records_lexical_returns(fst(p,s))=true ->evaluate(p,s)=(Some(panSem.Return out),t) ->exists e current,List.In e(lexical_returns(fst(p,s))) /\ reached(fst(p,s))(snd(p,s))(panLang.Return e)current/\eval current e=Some out).
pattern(p,s);apply(well_founded_induction eval_lt_wf).
clear p s;intros[p s]IH t out Check Run;cbn[fst snd]in*.
assert(Desc:forall q en,child_run p s q en ->records_lexical_returns q=true -> (forall e,List.In e(lexical_returns q) ->List.In e(lexical_returns p)) ->forall last,evaluate(q,en)=(Some(panSem.Return out),last) ->exists e current,List.In e(lexical_returns p) /\ reached p s(panLang.Return e)current/\eval current e=Some out).
{ intros q en Step C In last E.
destruct(IH(q,en)(YN0 _ _ _ _ Step)last out C E)as(e&current&Member&At&Value).
exists e,current;split;[exact(In e Member)|split;[|exact Value]].
eapply reached_trans;[exact(reached_child _ _ _ _ _ _(reached_root p s)Step)|exact At]. }
clear IH;destruct p;cbn[records_lexical_returns]in Check;try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval s e)as[val|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate Run].
lazymatch type of Run with context[evaluate(p,?u)]=>set(entry:=u)in Run end.
destruct(evaluate(p,entry))as[r u]eqn:Tail;injection Run as Code _.
rewrite Code in Tail.
eapply Desc;[exact(dec_run _ _ _ _ _ _ V S)|exact Check|simpl;auto|exact Tail].
- destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| |]|],(eval s e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Check as[A B].
destruct(evaluate(p1,s))as[[code|]u]eqn:L.
+injection Run as Code _;rewrite Code in L.
eapply Desc;[exact(seq_left_run p1 p2 s)|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact L].
+eapply Desc;[exact(seq_right_run _ _ _ _ L)|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- apply Bool.andb_true_iff in Check as[A B].
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run e p1 p2 s w V)as Step.
destruct(negb _).
+eapply Desc;[exact Step|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact Run].
+eapply Desc;[exact Step|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
destruct(negb _)eqn:Z;[|discriminate Run].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
destruct(evaluate(p,dec_clock s))as[[code|]u]eqn:B.
+destruct code;try discriminate Run.
*eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
*injection Run as<- _.
eapply Desc;[exact(while_body_run _ _ _ _ V Nz Clock)|exact Check|simpl;auto|exact B].
+eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
- destruct o as[[[dest|][handler|]]|];try discriminate Check.
destruct(OPT_MMAP _ _);[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u];[destruct code|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
- destruct(OPT_MMAP _ _)as[args|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u]eqn:B;[destruct code|];try discriminate Run.
destruct(_&&_)%bool eqn:S;[|discriminate Run].
apply Bool.andb_true_iff in S as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(p,_))as[o next]eqn:Tail;injection Run as ->_.
eapply Desc;[eapply continuation_run;[exists args;eauto|exact B|exact X|exact Y]|exact Check|simpl;auto|exact Tail].
- destruct(eval s e)as[val|]eqn:E;[|discriminate Run].
destruct(_<=?_)in Run;[|discriminate Run];injection Run as<- <-.
exists e,s;split;[simpl;auto|split;[apply reached_root|exact E]].
Qed.
End QaVS.
Module QaVT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qax QrZ QxW QsY QaVR QaVQ QwM QHP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YGk {F}(s:state 64 F)arr(count lo hi:N):Prop:=forall i,i<count ->exists ptr len,descriptor s arr(n2w i)ptr len/\ lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Definition Yciw {F}(s:state 64 F)db arr count lo hi:=Yp6 s db(fun row=>exists i,i<count/\row=Yn3 arr(n2w i)) /\ YGk s arr count lo hi.
Local Lemma Ycix {F}(s t:state 64 F)e out:evaluate(panLang.Return e,s)=(Some(panSem.Return out),t) ->eval s e=Some out.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]eqn:E;[|discriminate].
destruct(_<=?_);[intros[= <- _];reflexivity|discriminate].
Qed.
Local Example database_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)], (Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem Yciy {F}(s t:state 64 F)db hash arr count lo hi ptr len:code s=Yi ->Ya s(strlit "db")db ->Ya s(strlit "hash")hash ->Yciw s db arr count lo hi ->evaluate(Yh guestFn_nodedb_lookup,s)= (Some(panSem.Return(Y0C(n2w 1)ptr len)),t) ->exists i,i<count/\descriptor s arr(n2w i)ptr len/\lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros C DB Hash[Values Rows]Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&shape&result&found&final&Args&Code&Get&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite DB,Hash in Args;injection Args as<-.
unfold lookup_code in Code;rewrite C,database_get_decl in Code.
destruct(_&&_)%bool;[injection Code as<- <- <-|discriminate Code].
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YwX entry found result C Get)as Frame.
destruct(YMw entry found result Get)as[Miss|(at_hit&value&_&_&Hit)].
{ subst result.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail.
rewrite FLOOKUP_UPDATE in Tail.
change(evaluate(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]),set_var(strlit "r")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals s)found))= (Some(panSem.Return(Y0C(n2w 1)ptr len)),final))in Tail.
pose proof(Ycix _ _ _ _ Tail)as Read;discriminate Read. }
subst result.
apply Y6f in Tail;[|reflexivity];destruct Tail as[NoneFound|Yes].
{ pose proof(Ycix _ _ _ _ NoneFound)as Read;discriminate Read. }
lazymatch type of Yes with evaluate(_,?st)=_=>set(current:=st)in*end.
pose proof(Ycix _ _ _ _ Yes)as Read.
destruct(Ycis current _ _ _ _ _ Read)as(_&P&N).
destruct(Yb5F _ _ _ P)as(row&Address&_&WordP).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);value]))by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in Address;rewrite Binding in Address;injection Address as Pointer;subst value.
destruct(Yb5F _ _ _ N)as(pos&AddrN&_&WordN).
cbn[eval extra.OPT_MMAP]in AddrN;rewrite Binding in AddrN.
change(Some(ValWord(row+(n2w 8+n2w 0))%w)=Some(ValWord pos))in AddrN.
rewrite(proj1 WORD_ADD_0)in AddrN;injection AddrN as LenCell;subst pos.
assert(Own:Yp6 entry db(fun address=>exists i,i<count/\address=Yn3 arr(n2w i)))by exact Values.
destruct(YOr entry found db hash row _ C eq_refl eq_refl Own Get)as(i&I& ->).
destruct(Rows i I)as(p0&n0& [P0 N0] &Low&High).
change(memory(Yl found)(Yn3 arr(n2w i))=panSem.Word ptr)in WordP.
change(memory(Yl found)(Yn3 arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
rewrite Frame in WordP,WordN.
change(memory s(Yn3 arr(n2w i))=panSem.Word ptr)in WordP.
change(memory s(Yn3 arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
change(memory s(Yn3 arr(n2w i))=panSem.Word p0)in P0.
change(memory s(Yn3 arr(n2w i)+n2w 8)%w=panSem.Word n0)in N0.
rewrite WordP in P0;rewrite WordN in N0;injection P0 as<-;injection N0 as<-.
exists i;repeat split;assumption.
Qed.
Import QaVS.
Local Definition Yciz:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition Ycj0:exp 64:=panLang.RStruct[Const(n2w 1);panLang.Load One(RField 1(Var Local(strlit "r")));panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "r"));Const(n2w 8)])].
Lemma Ycj1 {F}(s t:state 64 F)out:evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->out=Y0C(n2w 0)(n2w 0)(n2w 0) \/exists p n,out=panSem.RStruct[ValWord(n2w 1);p;n].
Proof.
intro Run.
destruct(Yciv(Yh guestFn_nodedb_lookup)s t out eq_refl Run)as(e&entry&In&_&Value).
change(List.In e[Yciz;Ycj0])in In.
destruct In as[<-|[<-|[]]].
- left;injection Value as<-;reflexivity.
- right;unfold Ycj0 in Value.
lazymatch type of Value with eval _(panLang.RStruct[_;?p;?n])=_=>remember p as ptr_expr in Value;remember n as len_expr in Value end.
cbn[eval extra.OPT_MMAP]in Value.
destruct(eval entry ptr_expr)as[p|],(eval entry len_expr)as[n|];try discriminate Value.
exists p,n;injection Value as<-;reflexivity.
Qed.
End QaVT.
Module QaVU.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaVT QxW Qaa.
Open Scope N_scope.
Local Lemma Ycj2 {F}(s t:state 64 F)arr count lo hi slot:w2n arr+16*count<=w2n slot ->YGk s arr count lo hi -> (forall a,a<>slot ->memory t a=memory s a) ->YGk t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p&n&Cell&Span).
exists p,n;split;[|exact Span].
unfold descriptor in*;rewrite !Keep;[exact Cell| |].
- intro E;apply(f_equal w2n)in E.
rewrite(proj2(YAB arr i 8)),Yo in E by(pose proof(w2n_lt slot);lia);lia.
- intro E;apply(f_equal w2n)in E.
rewrite(proj1(YAB arr i 8)),Yo in E by(pose proof(w2n_lt slot);lia);lia.
Qed.
Lemma Ycj3 {F}(s t:state 64 F)arr i lo hi:w2n arr+16*(i+1)<=dimword 64 ->YGk s arr i lo hi -> (forall a,a<>Yn3 arr(n2w i) ->memory t a=memory s a) ->YGk t arr i lo hi.
Proof.
intros Fit Rows Keep;apply(Ycj2 s t arr i lo hi(Yn3 arr(n2w i))); [|exact Rows|exact Keep].
rewrite(proj1(YAB arr i 8)),Yo by lia;lia.
Qed.
Theorem Ycj4 {F}(s t:state 64 F)arr p i begin finish lo hi:w2n arr+16*(i+1)<=dimword 64 ->hi<dimword 64 ->lo<=w2n p ->begin<=finish ->w2n p+finish<=hi ->YGk s arr i lo hi ->memory s(Yn3 arr(n2w i))=panSem.Word(p+n2w begin)%w ->memory t(Yn3 arr(n2w i)+n2w 8)%w=panSem.Word(n2w(finish-begin)) -> (forall a,a<>(Yn3 arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->YGk t arr(i+1)lo hi.
Proof.
intros Fit Limit L Sorted R Rows Pending Length Keep.
assert(LengthAddress:w2n(Yn3 arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(YAB arr i 8)),Yo by lia;lia. }
assert(Older:YGk t arr i lo hi)by(apply(Ycj2 s t arr i lo hi(Yn3 arr(n2w i)+n2w 8)%w); [rewrite LengthAddress;lia|exact Rows|exact Keep]).
intros j J;destruct(N.eq_dec j i)as[->|Different];[|apply Older;lia].
exists(p+n2w begin)%w,(n2w(finish-begin));split.
- unfold descriptor;split;[rewrite Keep;[exact Pending|]|exact Length].
intro E;apply(f_equal w2n)in E;rewrite LengthAddress in E.
rewrite(proj1(YAB arr i 8)),Yo in E by lia;lia.
- rewrite Yo,w2n_n2w,N.mod_small by lia;lia.
Qed.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import QU QaH Q4L QhI Q3t Qdc.
Definition Ycj5 i finish:prog 64:=Store(Ybxp(strlit i))(Op asm.Sub[loc finish;loc "prev"]).
Theorem Ycj6 {F}(s t:state 64 F)i_key finish_key arr i data previous limit lo hi:0<i ->w2n arr+16*i<=dimword 64 ->hi<dimword 64 ->lo<=w2n data ->w2n previous<=w2n limit ->w2n data+w2n limit<=hi ->Ya s(strlit "arr")arr ->Ya s(strlit i_key)(n2w i) ->Ya s(strlit finish_key)limit ->Ya s(strlit "prev")previous ->YGk s arr(i-1)lo hi ->memory s(Yn3 arr(n2w(i-1)))=panSem.Word(data+previous)%w ->evaluate(Ycj5 i_key finish_key,s)=(None,t) ->YGk t arr i lo hi/\ forall a,a<>(Yn3 arr(n2w(i-1))+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Positive Fit Limit L Sorted R A I Fin Prev Rows Pending Run.
assert(Addr:eval s(Ybxp(strlit i_key))=Some(ValWord(Yn3 arr(n2w(i-1))+n2w 8)%w)).
{ rewrite(Ybxq s _ _ _ A I),(proj2(YAB arr(i-1)8)).
assert(Shift:i*16=(i-1)*16+16)by lia.
rewrite Shift,<-!word_add_n2w.
f_equal;f_equal;stack_removeProof.wring. }
assert(Val:eval s(Op asm.Sub[loc finish_key;loc "prev"])=Some(ValWord(n2w(w2n limit-w2n previous)))).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite Fin,Prev.
change(Some(ValWord(limit-previous)%w)=Some(ValWord(n2w(w2n limit-w2n previous)))).
rewrite<-(n2w_w2n(limit-previous)%w)at 1;rewrite word_sub_w2n by(apply WORD_LS;exact Sorted);reflexivity. }
destruct(YbS s t _ _ _ _ Addr Val Run)as(_&Written&Keep).
split;[|exact Keep].
assert(Width:w2n arr+16*(i-1+1)<=dimword 64)by lia.
pose proof(Ycj4 s t arr data(i-1)(w2n previous)(w2n limit)lo hi Width Limit L Sorted R Rows ltac:(rewrite n2w_w2n;exact Pending)Written Keep)as After.
replace(i-1+1)with i in After by lia;exact After.
Qed.
Theorem Ycj7 {F}(s t:state 64 F)arr i data offset lo hi:w2n arr+16*(i+1)<=dimword 64 ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "o")offset ->YGk s arr i lo hi ->evaluate(Ybxx,s)=(None,t) ->YGk t arr i lo hi/\ memory t(Yn3 arr(n2w i))=panSem.Word(data+offset)%w.
Proof.
intros Fit A I P Off Rows Run.
assert(Addr:eval s(indexed_address(strlit "arr")(strlit "i")16)=Some(ValWord(Yn3 arr(n2w i))))by exact(Yvc _ _ _ _ _ _ A I).
assert(Val:eval s(Op asm.Add[loc "p";loc "o"])=Some(ValWord(data+offset)%w)).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite P,Off.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some(ValWord(data+offset)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbS s t _ _ _ _ Addr Val Run)as(_&Ptr&Keep).
exact(conj(Ycj3 s t arr i lo hi Fit Rows Keep)Ptr).
Qed.
End QaVU.
Module QaVV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Q3t QaGW QaVU QaVT QxW QN QT QU QaB Qbc QaZ QbB QaM QaB9 Qdc QaY Qgv QdB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition Ycj8:exp 64:=Cmp asm.NotEqual(Const(n2w 0)) (Op asm.Or[Cmp asm.Lower(loc "o")(loc "first");Cmp asm.Lower(loc "len")(loc "o");Cmp asm.Lower(loc "o")(loc "prev")]).
Local Lemma Ycj9 {F}(s t:state 64 F)first last next len:code s=Yi ->Ya s(strlit "first")first ->Ya s(strlit "prev")last ->Ya s(strlit "o")next ->Ya s(strlit "len")len ->evaluate(Ybxy,s)=(None,t) ->t=s/\w2n first<=w2n next/\w2n next<=w2n len/\w2n last<=w2n next.
Proof.
intros C Fst Prev Next Len Run.
change(evaluate(If Ycj8(discard "ssz_fail"[Const(n2w 23)])panLang.Skip,s)=(None,t))in Run.
pose proof(YbyX s t _ _ C Run)as Guard.
rewrite(YWN _ _ _ _ Guard),evaluate_eqn in Run;injection Run as<-.
split;[reflexivity|].
unfold Ycj8,loc in Guard;cbn[eval extra.OPT_MMAP]in Guard;rewrite Fst,Prev,Next,Len in Guard.
cbn[ValWord asm.word_cmp]in Guard;rewrite !word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n next)(w2n first)),(N.ltb_spec(w2n len)(w2n next)), (N.ltb_spec(w2n next)(w2n last));try discriminate Guard;lia.
Qed.
Local Lemma YcjA {F}(s:state 64 F)i:i<1073741824 ->Ya s(strlit "i")(n2w i) ->eval s(Cmp asm.Less(Const(n2w 0))(loc "i"))=Some(ValWord(if 0<?i then n2w 1 else n2w 0)).
Proof.
intros Small I;cbn[loc eval];rewrite I;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs.
unfold Zs;change(INT_MIN 64)with 9223372036854775808.
rewrite word_0_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|].
change((9223372036854775808<=?0)%N)with false.
assert(Same:((Z.of_N 0<?Z.of_N i)%Z)=(0<?i)%N).
{ destruct(Z.ltb_spec(Z.of_N 0)(Z.of_N i)),(N.ltb_spec 0 i);try lia;reflexivity. }
change(Some(ValWord(if(Z.of_N 0<? Z.of_N i)%Z then(n2w 1:word 64)else n2w 0)) =Some(ValWord(if(0<? i)%N then(n2w 1:word 64)else n2w 0))).
rewrite Same;reflexivity.
Qed.
Definition YcjB {F}(s:state 64 F)arr data i previous lo hi:Prop:=YGk s arr(i-1)lo hi/\ (i=0 \/memory s(Yn3 arr(n2w(i-1)))=panSem.Word(data+previous)%w).
Theorem YcjC {F}(s t:state 64 F)arr data len first j previous lo hi:code s=Yi ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")previous ->YcjB s arr data j previous lo hi ->evaluate(split_row,s)=(None,t) ->exists next,Ya t(strlit "i")(n2w(j+1)) /\Ya t(strlit "prev")next/\ w2n next<=w2n len/\YcjB t arr data(j+1)next lo hi.
Proof.
intros C Small Fit L R Limit A P Len First I Prev[Rows Pending]Run.
pose proof Run as Whole.
rewrite Yby0 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&final&Value&Body& ->).
destruct(Yx1 _ _ _ _ Value)as(next& ->).
set(entry:=set_var(strlit "o")(ValWord next)s)in*.
assert(LoadLocal:forall k w,k<>strlit "o" ->Ya s k w ->Ya entry k w)by(intros k w Different W;apply Yat;[congruence|exact W]).
assert(Ae:Ya entry(strlit "arr")arr)by(apply LoadLocal;[discriminate|exact A]).
assert(Pe:Ya entry(strlit "p")data)by(apply LoadLocal;[discriminate|exact P]).
assert(Ie:Ya entry(strlit "i")(n2w j))by(apply LoadLocal;[discriminate|exact I]).
assert(Oe:Ya entry(strlit "o")next)by apply YaT.
destruct(Ya1 _ _ _ _ Body)as(checked&Check&Tail).
destruct(Ycj9 entry checked first previous next len C(LoadLocal(strlit "first")first ltac:(discriminate)First) (LoadLocal(strlit "prev")previous ltac:(discriminate)Prev)Oe(LoadLocal(strlit "len")len ltac:(discriminate)Len)Check)as(-> &Starts&Bounds&Increasing).
destruct(Ya1 _ _ _ _ Tail)as(mid&Maybe&Rest).
assert(BeforePointer:YGk mid arr j lo hi/\locals mid=locals entry).
{ unfold Ybxw in Maybe;rewrite(evaluate_eqn(If _ _ _))in Maybe;cbn[evaluate_body]in Maybe.
rewrite(YcjA _ _ Small Ie)in Maybe.
destruct(N.ltb_spec 0 j)as[Pos|Zero]in Maybe.
- change(evaluate(Ybxv,entry)=(None,mid))in Maybe.
split.
+apply(proj1(Ycj6 entry mid "i" "o" arr j data previous next lo hi Pos ltac:(lia)Limit L Increasing ltac:(lia)Ae Ie Oe(LoadLocal(strlit "prev")previous ltac:(discriminate)Prev)Rows ltac:(destruct Pending;[lia|assumption])Maybe)).
+exact(proj1(Ybl _ _ _ _ Maybe)).
- change(evaluate(panLang.Skip,entry)=(None,mid))in Maybe;rewrite evaluate_eqn in Maybe.
injection Maybe as<-;split;[intros i Earlier;lia|reflexivity]. }
destruct BeforePointer as(PreviousRows&Loc).
destruct(Ya1 _ _ _ _ Rest)as(u&Put&Advance).
assert(Fixed:forall k w,Ya entry k w ->Ya mid k w)by(intros k w W;unfold Ya;rewrite Loc;exact W).
destruct(Ycj7 mid u arr j data next lo hi Fit(Fixed _ _ Ae) (Fixed _ _ Ie)(Fixed _ _ Pe)(Fixed _ _ Oe)PreviousRows Put)as(Completed&Pointer).
destruct(Ya1 _ _ _ _ Advance)as(moved&MovePrev&Bump).
destruct(YcZ _ _ _ _ MovePrev)as(o&Read& ->).
cbn[loc eval]in Read;rewrite(proj1(Ybl _ _ _ _ Put)),Loc,Oe in Read;injection Read as<-.
destruct(YcZ _ _ _ _ Bump)as(idx&_& ->).
exists next;split.
- pose proof(YhZ(strlit "i")split_row 1 eq_refl s _ I)as Step.
rewrite Whole,word_add_n2w in Step;exact Step.
- split.
+apply Ycw;[discriminate|apply Yat;[discriminate|apply YaT]].
+split;[exact Bounds|split;rewrite N.add_sub;[exact Completed|right;exact Pointer]].
Qed.
End QaVV.
Module QaVW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Q3t Q6z QaGP QaVU QaVV QaVT QN QT QU Qbc QaM Qam Qa1 Qaz QdM QaO Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YcjD k:List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->QaO.framed k split_row=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
Theorem YcjE {F}(s t:state 64 F)arr data len first n i prev lo hi:code s=Yi ->n<1073741824 ->i<=n ->w2n arr+16*n<=dimword 64 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "prev")prev ->w2n prev<=w2n len ->YcjB s arr data i prev lo hi ->evaluate(While YV4 split_row,s)=(None,t) ->exists last,Ya t(strlit "prev")last/\w2n last<=w2n len/\YcjB t arr data n last lo hi.
Proof.
intros C Small Le Fits L R Limit A P Len First Count I Prev PrevLen Rows Run.
revert C i Le A P Len First Count I prev Prev PrevLen Rows Run.
remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Code i Le Arr Data Len First Count I prev Prev PrevLen Rows Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yby3 s i n I Count Le Small)in Run.
destruct(N.ltb_spec i n)as[More|Done]in Run.
2:{ injection Run as<-;assert(Same:i=n)by lia;subst i;exists prev;auto. }
cbn[ValWord negb]in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[ret|]u]eqn:E in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ E)as Flow.
destruct ret;try exact(ltac:(contradiction)).
all:discriminate Run. }
destruct(YcjC(dec_clock s)u arr data len first i prev lo hi Code ltac:(lia)ltac:(lia)L R Limit Arr Data Len First I Prev Rows E)as(next&Ix&Previous&NextLen&Filled).
assert(Keep:forall k w,List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->Ya s k w ->Ya u k w).
{ intros k w Member Old;unfold Ya;rewrite(QaO.Ybf k split_row(YcjD k Member)(dec_clock s)u None E Logic.I);exact Old. }
pose proof(panSem.evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
refine(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ E)Code) (i+1)_ _ _ _ _ _ Ix next Previous NextLen Filled Run).
- lia.
- exact(Keep(strlit "arr")arr ltac:(cbn;auto)Arr).
- exact(Keep(strlit "p")data ltac:(cbn;auto)Data).
- exact(Keep(strlit "len")len ltac:(cbn;auto)Len).
- exact(Keep(strlit "first")first ltac:(cbn;auto)First).
- exact(Keep(strlit "count") (n2w n)ltac:(cbn;auto 8)Count).
Qed.
Theorem YcjF {F}(s t:state 64 F)arr data len first n lo hi ret:code s=Yi ->0<n<1073741824 ->w2n arr+16*n<=dimword 64 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->evaluate(Ybxu,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\YGk t arr n lo hi.
Proof.
intros C CountFit Fits L R Limit Range A P Len Fst Count Run.
rewrite Yby7 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &Body& ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(value&z&V&Tail& ->).
assert(F0:Ya init(strlit "first")first)by(apply Yat;[discriminate|exact Fst]).
cbn[loc eval]in V;rewrite F0 in V;injection V as<-.
set(entry:=set_var(strlit "prev")(ValWord first)init)in*.
destruct(Qaz.YdE(While YV4 split_row)_ _ _ _(fun st fin r E=>YfQ(While YV4 split_row)eq_refl st fin(Some(panSem.Return r))E)Tail)as(loop_end&Loop&Finish).
assert(Fixed:forall k w,k<>strlit "i" ->k<>strlit "prev" ->Ya s k w ->Ya entry k w).
{ intros k w I Prev W;apply Yat;[congruence|apply Yat;[congruence|exact W]]. }
assert(Ae:Ya entry(strlit "arr")arr)by(apply Fixed;[discriminate|discriminate|exact A]).
assert(Le:Ya entry(strlit "len")len)by(apply Fixed;[discriminate|discriminate|exact Len]).
assert(Ce:Ya entry(strlit "count")(n2w n))by(apply Fixed;[discriminate|discriminate|exact Count]).
destruct(YcjE entry loop_end arr data len first n 0 first lo hi C(proj2 CountFit)ltac:(lia)Fits L R Limit Ae ltac:(apply Fixed;[discriminate|discriminate|exact P])Le ltac:(apply Fixed;[discriminate|discriminate|exact Fst])Ce ltac:(apply Yat;[discriminate|apply YaT])ltac:(apply YaT)Range ltac:(split;[intros j J;lia|auto])Loop)as(last_offset&Saved&Below& [Rows Pending]).
assert(AtEnd:forall key w,QaO.framed key(While YV4 split_row)=true ->Ya entry key w ->Ya loop_end key w).
{ intros key w Checked Old;unfold Ya;rewrite(QaO.Ybf key(While YV4 split_row)Checked entry loop_end None Loop Logic.I);exact Old. }
assert(Az:Ya loop_end(strlit "arr")arr)by exact(AtEnd(strlit "arr")arr eq_refl Ae).
assert(Nz:Ya loop_end(strlit "count")(n2w n))by exact(AtEnd(strlit "count") (n2w n)eq_refl Ce).
destruct(YcY _ _ _ _ _ _ Finish)as(closed&Store&Exit).
destruct(Ycj6 loop_end closed "count" "len" arr n data last_offset len lo hi(proj1 CountFit)Fits Limit L Below R Az Nz(AtEnd(strlit "len")len eq_refl Le)Saved Rows ltac:(destruct Pending;[lia|assumption])Store)as(AllRows&_).
destruct(Ybl _ _ _ _ Store)as(Loc&_).
unfold Yby6 in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body eval extra.OPT_MMAP loc]in Exit.
rewrite Loc,Az,Nz in Exit;cbn[option.OPTION_BIND]in Exit.
destruct(_<=?_)in Exit;[injection Exit as<- <-|discriminate Exit].
exact(conj eq_refl AllRows).
Qed.
End QaVW.
Module QaVX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import panSem panProps.
Import Q5y QaNA QaGW QaGP QaVW Q4L QQ QaVT QN QT QU Qax Qbc QaB9 QaD Qdc QaY Qae Qad Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YcjG {F}(s t:state 64 F)g error next ret:code s=Yi ->evaluate(Seq(If g(discard "ssz_fail"[Const error])panLang.Skip)next,s)= (Some(panSem.Return ret),t) ->eval s g=Some(ValWord(n2w 0)) /\evaluate(next,s)=(Some(panSem.Return ret),t).
Proof.
intros C Run.
destruct(YaE(If g(discard "ssz_fail"[Const error])panLang.Skip)next s t ret eq_refl Run)as(u&Guard&Rest).
pose proof(YbyX s u g error C Guard)as No.
rewrite(YWN _ _ _ _ No),evaluate_eqn in Guard;injection Guard as<-.
exact(conj No Rest).
Qed.
Local Definition first_offset_test:exp 64:=Cmp asm.NotEqual(Const(n2w 0)) (Op asm.Or[Cmp asm.Equal(loc "first")(Const(n2w 0));Cmp asm.NotEqual(Op asm.And[loc "first";Const(n2w 3)])(Const(n2w 0));Cmp asm.Lower(loc "len")(loc "first")]).
Lemma YcjH {F}(s:state 64 F)first len:Ya s(strlit "first")first ->Ya s(strlit "len")len ->eval s first_offset_test=Some(ValWord(n2w 0)) ->4<=w2n first/\w2n first<=w2n len.
Proof.
intros First Len Check.
unfold first_offset_test,loc in Check;cbn[eval extra.OPT_MMAP]in Check;rewrite First,Len in Check.
cbn[ValWord asm.word_cmp]in Check;rewrite word_lo_w2n in Check.
assert(MaskWord:(first&& (n2w 3&&word_1comp(n2w 0)))%w=(first&&n2w 3)%w).
{ apply(f_equal(fun x=>word_and first x));vm_compute;reflexivity. }
change(Some(ValWord(if negb(bool_decide((n2w 0:word 64)= ((if bool_decide(first=n2w 0)then n2w 1 else n2w 0) || ((if negb(bool_decide((first&& (n2w 3&&word_1comp(n2w 0)))%w=(n2w 0:word 64)))then n2w 1 else n2w 0) || ((if w2n len<?w2n first then n2w 1 else n2w 0) ||n2w 0)))%w))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Check.
rewrite MaskWord in Check.
destruct(bool_decide(first=n2w 0))eqn:Zero, (bool_decide((first&&n2w 3)%w=(n2w 0:word 64)))eqn:Aligned, (N.ltb_spec(w2n len)(w2n first))as[Large|Fit];try discriminate Check.
assert(Nonzero:first<>n2w 0).
{ intro H;pose proof(proj2(bool_decide_spec _)H)as Eq;congruence. }
apply bool_decide_spec in Aligned.
assert(A:aligned 2 first).
{ apply aligned_bitwise_and;change((first&&n2w 3)%w=n2w 0);exact Aligned. }
apply aligned_iff in A;change(w2n first mod 4=0)in A.
split;[|exact Fit].
destruct(N.lt_ge_cases(w2n first)4)as[H|H];[|exact H].
rewrite N.mod_small in A by exact H.
exfalso;apply Nonzero;exact(proj1(w2n_11 first(n2w 0))A).
Qed.
Local Lemma YcjI {F}(s t:state 64 F)data len first n lo hi base ret:mapped s ->Yn s base ->8<=w2n base<=w2n Yy ->0<n<1073741824 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->evaluate(Ybxl,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord base;ValWord(n2w n)] /\ YGk t base n lo hi/\Ybxr s t base.
Proof.
intros M Hp Base CountFit L R Limit FirstBound P Len First Count Run.
pose proof(Yby9 s t ret base n M Hp Base Count(proj2 CountFit)Run)as Keep.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final&Args&Look&Call&Rest& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u _ val(proj1 M)eq_refl Call)as(arr&H&Fit&Frontier& -> &Mem&G)end.
change(Yn s arr)in H;unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
assert(Extent:w2n base+16*n<=dimword 64).
{ specialize(Fit(proj2 Base)).
change(w2n base+w2n((n2w n:word 64)*n2w 16)%w<=w2n(Yac base((n2w n:word 64)*n2w 16)%w))in Fit.
assert(Bytes:w2n((n2w n:word 64)*n2w 16)%w=16*n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Bytes in Fit.
pose proof(w2n_lt(Yac base((n2w n:word 64)*n2w 16)%w));lia. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Context:forall key w,key<>strlit "arr" ->Ya s key w ->Ya entry key w).
{ intros key w Different W;apply Yat;[congruence|exact W]. }
destruct(YcjF entry final base data len first n lo hi ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))CountFit Extent L R Limit FirstBound(YaT _ _ _) (Context(strlit "p")data ltac:(discriminate)P) (Context(strlit "len")len ltac:(discriminate)Len) (Context(strlit "first")first ltac:(discriminate)First) (Context(strlit "count") (n2w n)ltac:(discriminate)Count)Rest)as(Result&Rows).
exact(conj Result(conj Rows Keep)).
Qed.
Theorem YcjJ {F}(s t:state 64 F)data len lo hi base ret:mapped s ->Yn s base ->8<=w2n base<=w2n Yy ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->evaluate(YcPy,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\ n<1073741824/\YGk t arr n lo hi/\Ybxr s t base.
Proof.
intros M Hp Base L R Limit P Len Run.
change(evaluate(Seq(If(Cmp asm.Equal(loc "len")(Const(n2w 0))) (panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0)]))panLang.Skip)YcPz,s)= (Some(panSem.Return ret),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval loc]in Run.
rewrite Len in Run;cbn[ValWord asm.word_cmp]in Run.
destruct(bool_decide(len=n2w 0))eqn:Empty in Run.
{ cbn[ValWord negb]in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run].
exists(n2w 0),0;split;[reflexivity|split;[lia|split;[intros i Below;lia|intros a _;reflexivity]]]. }
cbn[ValWord negb]in Run.
change(bool_decide((n2w 0:word 64)=n2w 0))with true in Run;cbn[negb]in Run.
rewrite(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq(If(Cmp asm.Lower(loc "len")(Const(n2w 4))) (discard "ssz_fail"[Const(n2w 20)])panLang.Skip)YcQ3,s)= (Some(panSem.Return ret),t))in Run.
destruct(YcjG s t _ _ _ _(proj1 M)Run)as(_&Offset).
destruct(returned_decl(strlit "first")One YcQ5 YcQ6 s t ret Offset)as(raw&after_first&Raw&Body& ->).
destruct(installed_split_first F s raw Raw)as(first& -> &Width).
set(first_entry:=set_var(strlit "first")(ValWord first)s)in*.
change(evaluate(Seq(If first_offset_test(discard "ssz_fail"[Const(n2w 21)])panLang.Skip)count_binding,first_entry)=(Some(panSem.Return ret),after_first))in Body.
destruct(YcjG first_entry after_first _ _ _ _(proj1 M)Body)as(Check&BindCount).
assert(LenFirst:Ya first_entry(strlit "len")len)by(apply Yat;[discriminate|exact Len]).
destruct(YcjH first_entry first len(YaT _ _ _)LenFirst Check)as(FirstMin&FirstBound).
destruct(returned_decl(strlit "count")One YcQ0 count_body first_entry after_first ret BindCount)as(count&YcjK&Read&Tail& ->).
cbn[YcQ0 count_binding YcPz YcPy Yh guestFn_ssz_split_var_list panLang.body eval]in Read.
unfold first_entry in Read.
rewrite(YaT s(strlit "first")first)in Read;injection Read as<-.
set(n:=w2n first/4)in*.
assert(CountFit:0<n<1073741824).
{ change(w2n first<4294967296)in Width;unfold n;lia. }
assert(CountWord:word_lsr first 2=n2w n).
{ apply w2n_11;rewrite w2n_lsr,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
change(evaluate(count_body,set_var(strlit "count")(ValWord(word_lsr first 2))first_entry)= (Some(panSem.Return ret),YcjK))in Tail.
rewrite CountWord in Tail.
set(entry:=set_var(strlit "count")(ValWord(n2w n))first_entry)in*.
change(evaluate(Seq(If(Cmp asm.Lower(loc "lim")(loc "count")) (discard "ssz_fail"[Const(n2w 22)])panLang.Skip)Ybxl,entry)= (Some(panSem.Return ret),YcjK))in Tail.
destruct(YcjG entry YcjK _ _ _ _(proj1 M)Tail)as(_&Alloc).
assert(Context:forall key w,key<>strlit "count" ->key<>strlit "first" ->Ya s key w ->Ya entry key w).
{ intros key w Count First W;apply Yat;[congruence|apply Yat;[congruence|exact W]]. }
destruct(YcjI entry YcjK data len first n lo hi base ret M Hp Base CountFit L R Limit FirstBound(Context(strlit "p")data ltac:(discriminate)ltac:(discriminate)P) (Context(strlit "len")len ltac:(discriminate)ltac:(discriminate)Len)ltac:(apply Yat;[discriminate|apply YaT]) (YaT _ _ _)Alloc)as(Result&Rows&Keep).
exists base,n;exact(conj Result(conj(proj2 CountFit)(conj Rows Keep))).
Qed.
End QaVX.
Module QaVY.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVX QaNB QaVT Qae Q4L QQ QN QT QU Qax QaJ7 Qbf Qad Qdc QaJ6 QaJ4 QaS QxW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcjL {F}(s t:state 64 F)data len lim lo hi base ret:mapped s ->Yn s base ->8<=w2n base<=w2n Yy ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n len<=2^32 ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "lim")lim ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\ n<1073741824/\YGk t arr n lo hi/\(0<n ->arr=base) /\ YaK(w2n arr+16*n)(globals t) /\Ybxr s t base.
Proof.
intros M Hp Base L R Limit Width P Len Lim Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One])(strlit "ssz_split_var_list") [loc "p";loc "len";loc "lim"]YcQC,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final&Args&Look&Call&Rest& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite P,Len,Lim in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc94 _ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Pe:Ya entry(strlit "p")data)by(unfold Ya,entry;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Le:Ya entry(strlit "len")len)by(unfold Ya,entry;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YcjJ entry u data len lo hi base val M Hp Base L R Limit Pe Le Call)as(arr&n&Result&Count&Rows&Keep).
lazymatch type of Rest with evaluate(_,?st)=_=>set(tail_entry:=st)in Rest end.
assert(Val:FLOOKUP(locals tail_entry)(strlit "r")=Some val)by(unfold tail_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YcQD tail_entry final val ret Val Rest)as ->.
destruct(Yc90 entry u base data len val M Hp(proj2 Base)Pe Le Width Call)as(a&cnt&Answer&CntFit&_&Origin&Allocated).
unfold Yc8u in Answer;rewrite Result in Answer.
injection Answer as PtrEq CountEq;subst a.
rewrite !N.mod_small in CountEq by(change(dimword 64)with 18446744073709551616;lia).
subst cnt.
assert(C:code tail_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(YdA _(Yb2 3)YcQC eq_refl tail_entry final _ C Rest)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory u)in Mem.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
exists arr,n;split;[exact Result|split;[exact Count|split]].
- change(YGk final arr n lo hi);intros i Below.
destruct(Rows i Below)as(q&sz&Ptr&Size&Bounds).
exists q,sz;unfold descriptor;rewrite Mem;exact(conj Ptr(conj Size Bounds)).
- split;[exact Origin|split].
+change(YaK(w2n arr+16*n)(globals final));rewrite Global;exact Allocated.
+intros a Before;change(memory final a=memory s a);rewrite Mem;exact(Keep a Before).
Qed.
End QaVY.
Module QaVZ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVN QaVM QaVY QaVT QaGv QaGp QMc QaGm Qa2 QaS QQ QG QJ Qae Qac QN QT QU Qbc QaZ Qaa Qdc Qam QaH QaM QxW Qad Qdd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YcjM:=match YciO with|DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Local Definition YcjN off index:prog 64:=panLang.Store(increment(strlit "si")(n2w off))(RField index(loc "st0")).
Local Definition YcjO:prog 64:=Seq(YcjN 40 0)(Seq(YcjN 48 1)YcjM).
Local Definition YcjP:=Op Add[loc "wp";loc "w0"].
Local Definition YcjQ:=Op Sub[loc "w1";loc "w0"].
Local Lemma YcjR:YciO=DecCall(strlit "st0")(Comb[One;One])(strlit "decode_bytes_list") [YcjP;YcjQ;Const(n2w 9223372036854775807);Const(n2w 1024)]YcjO.
Proof. reflexivity. Qed.
Local Lemma YcjS:YbzZ 56[]YcjM.
Proof. verify_input_tail. Qed.
Local Lemma YcjT(data len:word 64)pc ls rt:lookup_code Yi(strlit "decode_bytes_list") [ValWord data;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some(pc,(ls,rt)) ->pc=Yh guestFn_decode_bytes_list/\ ls=(FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len) |+ (strlit "lim",ValWord(n2w 9223372036854775807)) |+ (strlit "maxb",ValWord(n2w 1024))).
Proof.
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)], (Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate].
Qed.
Local Lemma YcjU {F}(s t:state 64 F)si arr n:w2n si+96<dimword 64 ->Ya s(strlit "si")si ->FLOOKUP(locals s)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]) ->evaluate(Seq(YcjN 40 0)(YcjN 48 1),s)=(None,t) ->memory t(si+n2w 40)%w=panSem.Word arr/\ memory t(si+n2w 48)%w=panSem.Word(n2w n) /\ locals t=locals s/\globals t=globals s/\ (forall a,a<>(si+n2w 40)%w ->a<>(si+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Fit Si Pair Run;destruct(Ya1 _ _ _ _ Run)as(u&Put40&Put48).
destruct(Ybl _ _ _ _ Put40)as(L&G).
destruct(Ybl _ _ _ _ Put48)as(L' &G').
assert(V40:eval s(RField 0(loc "st0"))=Some(ValWord arr))by(cbn[eval loc];rewrite Pair;reflexivity).
assert(V48:eval u(RField 1(loc "st0"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite L,Pair;reflexivity).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L;exact Si).
destruct(YbS s u _ _ _ _(Ybh _ _ _ _ Si)V40 Put40)as(_&A&Frame1).
destruct(YbS u t _ _ _ _(Ybh _ _ _ _ Siu)V48 Put48)as(_&B&Frame2).
split.
{ rewrite Frame2;[exact A|].
intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[exact B|split;[congruence|split;[congruence|]]].
intros a N1 N2;rewrite Frame2,Frame1 by assumption;reflexivity.
Qed.
Theorem YcjV {F}(start s t:state 64 F) (wp wlen w1 si hp scratch:word 64)lo hi ret:mapped start ->reached QG.entry_call start YciO s ->Yn s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->lo<=w2n wp ->w2n wp+w2n wlen<=hi ->hi<=2^32 ->12<=w2n w1<=w2n wlen ->Ya s(strlit "wp")wp ->Ya s(strlit "w0")(n2w 12) ->Ya s(strlit "w1")w1 ->Ya s(strlit "si")si ->evaluate(YciO,s)=(Some(panSem.Return ret),t) ->exists arr n,n<1073741824/\memory t(si+n2w 40)%w=panSem.Word arr/\ memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YGk t arr n lo hi/\ (0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Order Wp W0 W1 Si Run.
rewrite YcjR in At,Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(args&pc&ls&rt&val&u&final&Args&Look&_&Call&_&StoresAt&Stores& ->).
set(p:=(wp+n2w 12)%w);set(len:=(w1-n2w 12)%w).
cbn[extra.OPT_MMAP YcjP YcjQ loc eval]in Args;rewrite Wp,W0,W1 in Args.
change(Some[ValWord(wp+(n2w 12+n2w 0))%w;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some args)in Args.
rewrite(proj1 WORD_ADD_0)in Args;change(wp+n2w 12)%w with p in Args;injection Args as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite(proj1 Ms)in Look.
destruct(YcjT _ _ _ _ _ Look)as[-> ->].
assert(Limit64:hi<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Limit;lia).
destruct(YciN wp wlen(n2w 12)w1 lo hi L R Limit64(proj1 Order)(proj2 Order))as(Plo&Phi).
change(lo<=w2n p)in Plo;change(w2n p+w2n len<=hi)in Phi.
assert(LenFit:w2n len<=2^32)by(pose proof(N.le_0_l(w2n p));lia).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YcjL entry u p len(n2w 9223372036854775807)lo hi hp val Ms Hp ltac:(lia)Plo Phi Limit64 LenFit ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Call)as(arr&n& -> &Count&Rows&Origin&Allocated&_).
assert(HPu:YaK(w2n hp)(globals u)).
{ exact(QaGm.decoder_heap_sound(w2n hp)(strlit "decode_bytes_list")eq_refl _ _ _ _ Look(dec_clock s)u _ Ms ltac:(exists hp;split;[exact Hp|lia])Call). }
pose proof(YbL(strlit "ssz_offs")6(strlit "decode_bytes_list")eq_refl _ _ _ _ Look entry u _(proj1 Ms)Call)as Scu.
lazymatch type of Stores with evaluate(_,?st)=_=>set(put_entry:=st)in*end.
assert(Sie:Ya put_entry(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
assert(Pair:FLOOKUP(locals put_entry)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))by(unfold put_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold YcjO in Stores,StoresAt.
destruct(YcY _ _ _ _ _ _ Stores)as(half&S40&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(done&S48&Tail).
assert(Both:evaluate(Seq(YcjN 40 0)(YcjN 48 1),put_entry)=(None,done))by(unfold YcjN;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,S40;exact S48).
destruct(YcjU put_entry done si arr n ltac:(pose proof(w2n_lt hp);lia)Sie Pair Both)as(A&B&Loc&G&Keep).
assert(Done:reached QG.entry_call start YcjM done).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ S48)].
eapply reached_child;[exact StoresAt|exact(seq_right_run _ _ _ _ S40)]. }
assert(Frame:forall a,w2n scratch+40<=w2n a -> (w2n a<w2n si+56 \/w2n si+96<=w2n a) ->YaK(w2n a+8)(globals u) ->memory final a=memory done a).
{ intros a Low Sep H.
apply(YcjS F start done final si a scratch ret M Done);[|pose proof(w2n_lt hp);lia|exact Low|exact Sep|exact Tail].
split;[unfold Ya;rewrite Loc;exact Sie|split;[intros k sh Bad;discriminate Bad|]].
rewrite G;split;[exact(eq_trans Scu Sc)|exact H]. }
assert(Fields:forall off,40<=off<=48 ->memory final(si+n2w off)%w=memory done(si+n2w off)%w).
{ intros off Bound;apply Frame;rewrite Yo by(pose proof(w2n_lt hp);lia).
- lia.
- left;lia.
- destruct HPu as(h&H&Range);exists h;split;[exact H|lia]. }
exists arr,n;split;[exact Count|split].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Fields by lia;exact A.
- split.
+change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Fields by lia;exact B.
+split;[|split;[exact Origin|]].
2:{ change(YaK(w2n arr+16*n)(globals final)).
exact(Yql _(Ytj(w2n arr+16*n))_(QaGm.decoder_heap_sound(w2n arr+16*n))YcjM ltac:(vm_compute;reflexivity)done final _(path_mapped _ _ _ _ M Done)ltac:(rewrite G;exact Allocated)Tail Logic.I). }
change(YGk final arr n lo hi).
intros i Below;destruct(Rows i Below)as(q&sz& (Cell&Size) &Lower&Upper).
specialize(Origin ltac:(lia));subst arr.
destruct Allocated as(frontier&HFront&Range).
assert(CellFrame:forall k,k+8<=16 ->memory final(hp+n2w(i*16+k))%w=memory u(hp+n2w(i*16+k))%w).
{ intros k K;rewrite Frame.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt frontier);pose proof(w2n_lt hp);lia);lia.
- rewrite Yo by(pose proof(w2n_lt frontier);lia);lia.
- right;rewrite Yo by(pose proof(w2n_lt frontier);lia);lia.
- exists frontier;split;[exact HFront|rewrite Yo by(pose proof(w2n_lt frontier);lia);lia]. }
exists q,sz;split;[|auto].
unfold descriptor;rewrite(proj2(YAB hp i 8)),(proj1(YAB hp i 8)).
replace(i*16)with(i*16+0)at 1 by lia.
rewrite !CellFrame by lia.
rewrite N.add_0_r;rewrite(proj1(YAB hp i 8))in Cell.
rewrite(proj2(YAB hp i 8))in Size;exact(conj Cell Size).
Qed.
End QaVZ.
Module QaVa.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaVO QaVZ QaVT QaGv Qae QaS QQ QG QJ QN QT QU Qac Qad QxW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YcjW {F}(start s t:state 64 F)data bytes offset si hp scratch lo hi ret:mapped start ->reached QG.entry_call start Ybzz s ->Yn s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->Ya s(strlit "o_wit")offset ->Ya s(strlit "si")si ->evaluate(Ybzz,s)=(Some(panSem.Return ret),t) ->exists arr n,n<1073741824/\memory t(si+n2w 40)%w=panSem.Word arr/\ memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YGk t arr n lo hi/\ (0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Offset P Len Wit Rec Run.
assert(Fit:hi<dimword 64).
{ change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(YciW s t data bytes offset scratch hp lo hi ret(proj1(path_mapped _ _ _ _ M At))Sc ltac:(lia)L R Fit Offset P Len Wit Run)as(wp&wlen&w1&w2&entry&final&Wp&Wlen&W0&W1&W2&O1&O2&O3&Lo&Hi&Keeps&G&C&Call&Mem&GEnd&Reaches).
assert(Si:Ya entry(strlit "si")si).
{ apply Keeps;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|exact Rec]. }
destruct(YcjV start entry final wp wlen w1 si hp scratch lo hi ret M(Reaches _ _ At)ltac:(unfold Yn;rewrite G;exact Hp)ScSi SiHp Heap ltac:(rewrite G;exact Sc)Lo Hi Limit ltac:(lia)Wp W0 W1 Si Call)as(arr&n&Count&A&B&Rows&Origin&Extent).
exists arr,n;rewrite<-Mem,<-GEnd;split;[exact Count|split;[exact A|split;[exact B|]]].
split;[unfold YGk,QxW.descriptor in*;rewrite<-Mem;exact Rows|auto].
Qed.
End QaVa.
Module QaVb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaHF QaL7 QaGg QaGv QaVa QaVT QxW QG Qaa Qac Qae QaN Qfv Qcz Qbp QN QT QU Qbc Qdc QQ QaGm Qdd QaS Qa2 Qad Qax QMc QJ QAN Qep.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YcjX:=match Ybyy with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition YcjY(p:prog 64):bool:=match p with|Dec k _ _ _=>bool_decide(k=strlit "wp")|_=>false end.
Local Definition YcjZ:=List.map strlit["p";"len";"o_wit";"si"].
Local Lemma Ycja {F}(start s t:state 64 F) (data bytes offset si scratch:word 64)lo hi ret:mapped start ->reached QG.entry_call start Ybyy s ->Yn s si ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->Ya s(strlit "o_wit")offset ->evaluate(Ybyy,s)=(Some(panSem.Return ret),t) ->ret=ValWord si/\exists arr n,n<1073741824/\memory t(si+n2w 40)%w=panSem.Word arr/\ memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YGk t arr n lo hi/\ (0<n ->w2n si+96<=w2n arr) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi Heap Sc L R Limit Offset P Len Wit Run.
change(reached QG.entry_call start(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]YcjX)s)in At.
change(evaluate(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]YcjX,s)= (Some(panSem.Return ret),t))in Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(args&pc&ls&rt&val&u&final&Args&Look&_&Alloc&_&BodyAt&Body& ->).
injection Args as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold lookup_code in Look;rewrite(proj1 Ms),Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st u(n2w 96)val(proj1 Ms)eq_refl Alloc)as(ptr&H&Room&Top& -> &_&G)end.
change(Yn s ptr)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Si:Ya entry(strlit "si")si)by apply YaT.
assert(Initial:forall key w,key<>strlit "si" ->Ya s key w ->Ya entry key w)by(intros k w Different W;apply Yat;[congruence|exact W]).
assert(Site:prefix_target YcjY YcjZ YcjX=Some Ybzz)by reflexivity.
destruct(Yg9 _ _ _ _ Site _ _ _ _ _ BodyAt Body)as(witness_entry&witness_exit&Path&WitnessAt&Slots&Witness).
assert(Keep:forall k w,List.In k YcjZ ->Ya entry k w ->Ya witness_entry k w)by(intros k w K W;unfold Ya;rewrite(Slots k K);exact W).
destruct(YfM _ _ _ _ _ Path)as(cut&Cut&CutState).
pose proof(f_equal snd CutState)as CutGlobals.
assert(Floor:YaK(w2n si+96)(globals entry)).
{ exists(Yac si(n2w 96));change(globals entry)with(globals u);rewrite G,FLOOKUP_UPDATE.
split;[reflexivity|exact(conj(Room Heap)Top)]. }
assert(Mentry:mapped entry)by exact(path_mapped _ _ _ _ M BodyAt).
assert(Extent:YaK(w2n si+96)(globals witness_entry)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite<-CutGlobals.
exact(Yql _(Ytj(w2n si+96))_(QaGm.decoder_heap_sound(w2n si+96)) (before_mark YcjY YcjX)ltac:(vm_compute;reflexivity)entry cut _ Mentry Floor Cut Logic.I). }
assert(ScEnd:FLOOKUP(globals witness_entry)(strlit "ssz_offs")=Some(ValWord scratch)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite<-CutGlobals.
rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6) (before_mark YcjY YcjX)eq_refl entry cut _(proj1 Mentry)Cut).
change(FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)).
rewrite G,FLOOKUP_UPDATE;exact Sc. }
destruct Extent as(base&Base&Bounds).
destruct(YcjW start witness_entry witness_exit data bytes offset si base scratch lo hi ret M WitnessAt Base ScSi(proj1 Bounds)(proj2 Bounds)ScEnd L R Limit Offset(Keep(strlit "p")data ltac:(cbn;auto) (Initial(strlit "p")data ltac:(discriminate)P)) (Keep(strlit "len")bytes ltac:(cbn;auto) (Initial(strlit "len")bytes ltac:(discriminate)Len)) (Keep(strlit "o_wit")offset ltac:(cbn;auto 8) (Initial(strlit "o_wit")offset ltac:(discriminate)Wit)) (Keep(strlit "si")si ltac:(cbn;auto 8)Si)Witness)as(arr&n&Count&A&B&Rows&Origin&Allocated).
assert(Answer:ret=ValWord si).
{ assert(Last:prefix_target return_mark[strlit "si"]YcjX=Some(panLang.Return(loc "si")))by reflexivity.
destruct(checked_prefix _ _ _ _ Last _ _ _ _ _ BodyAt Body)as(last&r&_&RSlots&Return).
apply Yuw in Return;change(FLOOKUP(locals last)(strlit "si")=Some ret)in Return.
rewrite(RSlots _(or_introl eq_refl)),Si in Return;congruence. }
destruct(Ysm _ _ _ _ _ Path _ _ Witness)as(exit&Return&Data).
rewrite Body in Return;injection Return as<-.
pose proof(f_equal fst Data)as Mem;change(memory final=memory witness_exit)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals final=globals witness_exit)in Gl.
split;[exact Answer|exists arr,n;split;[exact Count|split]].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Mem;exact A.
- split.
+change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Mem;exact B.
+split.
*change(YGk final arr n lo hi);unfold YGk,descriptor in*.
rewrite Mem;exact Rows.
*split;[intros Positive;rewrite(Origin Positive);exact(proj1 Bounds)|].
change(YaK(w2n arr+16*n)(globals final));rewrite Gl;exact Allocated.
Qed.
Theorem Ycjb {F}(start s t:state 64 F) (data bytes si scratch limit:word 64)lo ret:mapped start ->reached QG.entry_call start Yc11 s ->Yn s si ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->lo<=w2n data ->w2n data+w2n bytes<=w2n limit ->w2n limit<=2^32 ->Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->evaluate(Yc11,s)=(Some(panSem.Return ret),t) ->ret=ValWord si/\exists arr n,n<1073741824/\memory t(si+n2w 40)%w=panSem.Word arr/\ memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YGk t arr n lo(w2n limit) /\ (0<n ->w2n si+96<=w2n arr) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M At Hp Gap Heap Sc Lower Range Limit P Len Run.
destruct(Yc12 start s t scratch data bytes si limit ret M At Sc Hp P Len Range Run)as(mid&Mid&Tail&G&Ptr&Length&Fit).
destruct(YcIJ start mid t scratch(data+n2w 2)%w(bytes-n2w 2)%w si limit ret M Mid ltac:(rewrite G;exact Sc)ltac:(unfold Yn;rewrite G;exact Hp)Ptr Length Gap Heap Fit Tail)as(u&last&offset&U&Rest&E&GU&P' &_&O&_&L' &Upper).
assert(Base:lo<=w2n(data+n2w 2)%w).
{ rewrite Yo;[lia|change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ycja start u last(data+n2w 2)%w(bytes-n2w 2)%w offset si scratch lo(w2n limit)ret M U ltac:(unfold Yn;rewrite GU,G;exact Hp)Gap Heap ltac:(rewrite GU,G;exact Sc)Base Fit Limit Upper P' L' O Rest)as(Out&arr&n&Count&A&B&Rows&Older&Extent).
pose proof(f_equal fst E)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd E)as Gl;change(globals t=globals last)in Gl.
split;[exact Out|exists arr,n;rewrite Mem,Gl;split;[exact Count|split;[exact A|split;[exact B|]]]].
split;[unfold YGk,descriptor;rewrite Mem;exact Rows|auto].
Qed.
End QaVb.
Module QaVc.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qa01 QU Qa0k Qa0j Qa6 Qg1.
Open Scope N_scope.
Import Qa0m Qaa.
Theorem Ycjc input base len addr(s t:state 64 HostMemory) :w2n addr+8<=w2n base ->w2n base+len+8<=dimword 64 ->inputStart+16+len<=inputEnd ->forall k old,k mod 8=0 ->k<=len+7 ->Ya s(strlit "i") (n2w k) ->Ya s(strlit "len") (n2w len) ->Ya s(strlit "p")base ->Ya s(strlit "w")old ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(While copy_guard copy_step,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros Below Limit Cap;change(1073741840+len<=1207959552)in Cap;revert s t.
enough(Loop:forall rem k,rem=len+7-k ->forall(s t:state 64 HostMemory)old,k mod 8=0 ->k<=len+7 ->Ya s(strlit "i") (n2w k) ->Ya s(strlit "len") (n2w len) ->Ya s(strlit "p")base ->Ya s(strlit "w")old ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(While copy_guard copy_step,s)=(None,t) ->memory t addr=memory s addr)by(intros s t k old;exact(Loop _ k eq_refl s t old)).
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros k ->s t old K Range I L P W Oracle Host Shared Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Small:k+8<dimword 64)by(change(k+8<18446744073709551616);lia).
rewrite(YaCO s k len I L ltac:(lia)ltac:(change(len<18446744073709551616);lia))in Run.
destruct(N.ltb_spec k len)as[More|Done].
2:{ change(negb(bool_decide(n2w 0=(n2w 0:word 64))))with false in Run.
injection Run as<-;reflexivity. }
change(negb(bool_decide(n2w 1=(n2w 0:word 64))))with true in Run.
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(copy_step,dec_clock s))as[[r|]mid]eqn:Step.
- destruct r;try discriminate Run.
+exfalso;exact(YaCP _ _ Step).
+exfalso;pose proof(YpR(strlit "i")copy_step 8 eq_refl(dec_clock s)_ I)as Post.
rewrite Step in Post;exact Post.
- assert(Room:inputStart+16+k+8<=inputEnd)by(change(1073741840+k+8<=1207959552);lia).
assert(Mapped:sh_memaddrs s(n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change((1073741840+k)mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change(1073741824<=1073741840+k<1207959552) ||change(1073741840+k<18446744073709551616);lia. }
destruct(YaCJ input k base old(dec_clock s)mid I P W Oracle Host Mapped Room Step)as(Written&Others&Valid&Host' &Loc).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&Sh&_&_&_&_&_&Oracle').
transitivity(memory mid addr);[|apply Others;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia].
eapply(IH(len+7-(k+8))ltac:(lia) (k+8)eq_refl mid t(word_of_bytes false(n2w 0) (YaCD input k(rich_list.COUNT_LIST 8)))).
+lia.
+lia.
+unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+rewrite Oracle';exact Oracle.
+exact Host'.
+rewrite Sh;exact Shared.
+exact Run.
Qed.
End QaVc.
Module QaVd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qa1h Qa0i Qa0m Qa01 QU Qa1 Qaz QhO QfC Qad QT QN Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaVc QfZ.
Lemma Ycjd input base addr(s t:state 64 HostMemory)ret:w2n base<=w2n Yy ->w2n addr+8<=w2n base ->aligned 3 base=true ->Ya s(strlit "len")(n2w(LENGTH input)) ->Ya s(strlit "p")base ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Base Below Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&ti& [= <-] &Ei& ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei)as(w&tw& [= <-] &Ew& ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(No:@YaMh HostMemory(fun _=>False) (While copy_guard copy_step))by(apply YaMi;exact YaMv).
destruct(YdE(While copy_guard copy_step)copy_ret entry tw ret No Ew)as(z&Loop&End).
assert(I:Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "w")(n2w 0) /\ Ya entry(strlit "len")(n2w(LENGTH input)) /\Ya entry(strlit "p")base).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as(I&W&L&P).
pose proof(YaMt entry z _ Domain L I Loop)as Fit.
assert(Cap:inputStart+16+YAE input<=inputEnd)by(change(YAE input<=134217712)in Fit;change(1073741840+YAE input<=1207959552);lia).
assert(Length:Ya entry(strlit "len")(n2w(YAE input)))by(unfold YAE;rewrite n2w_w2n;exact L).
destruct(YaCR input base _ entry z Al Cap 0 _ eq_refl ltac:(lia)I Length P W Oracle Host Domain ltac:(intros j _ J;lia)Loop)as(Pz&Lz&Copy).
assert(Limit:w2n base+YAE input+8<=dimword 64)by(change(w2n base<=2952790016)in Base;change(1073741840+YAE input<=1207959552)in Cap;change(w2n base+YAE input+8<=18446744073709551616);lia).
pose proof(Ycjc input base _ addr entry z Below Limit Cap 0 _ eq_refl ltac:(lia)I Length P W Oracle Host Domain Loop)as Keep.
rewrite evaluate_eqn in End;cbn[evaluate_body copy_ret copy_tail blob Yh guestFn_input_blob body eval extra.OPT_MMAP]in End.
unfold YAE in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn[option.OPTION_BIND Basics.compose]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
exact Keep.
Qed.
Theorem Ycje input base addr(s t:state 64 HostMemory)ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros C Hp B Below Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(len&fin& [= <-] &Main& ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in*end.
destruct(YdE _ _ start fin ret(YaMu _ _ _)Main)as(u&LengthRead&Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC8 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as<-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in*end.
apply Y4P in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&val&mid&last&Args&L&Run&Tail& ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybh after _ _(n2w 8)Len)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(C:code after=Yi),Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry mid _ _ C Narg Run)as(p&At&_&_& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
pose proof(YaMx entry mid _ C Run)as Ffi.
destruct(evaluate_invariants _ _ _ _ Run)as(_&Shared&_).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a)in*end.
change(memory last addr=memory s addr);transitivity(memory cont addr);[|change(memory mid addr=memory s addr);rewrite Mem;reflexivity].
refine(Ycjd input base addr cont last ret B Below Align _ _ _ _ _ Tail).
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont)with(sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.
End QaVd.
Module QaVe.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qbo QaZ QaN QdM.
Open Scope N_scope.
Local Opaque evaluate.
Section Stores.
Context {F:Type}.
Definition Ycjf(p:prog 64)(P Q Safe:state 64 F->Prop):= (forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) /\ (forall s u a e,P s ->reached p s(Store a e)u ->Safe u).
Lemma Ycjg p(P Q S P' Q':state 64 F->Prop): (forall s,P' s ->P s) ->(forall s,Q s ->Q' s) ->Ycjf p P Q S ->Ycjf p P' Q' S.
Proof. intros A B(Post&Obs);split;intros;eauto. Qed.
Lemma Ycjh a b P I Q S:Ycjf a P I S ->Ycjf b I Q S ->Ycjf(Seq a b)P Q S.
Proof.
intros(A&SA)(B&SB);split.
- intros s t H E;destruct(Ya1 _ _ _ _ E)as(u&First&End);eauto.
- intros s u addr e H R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Definition Ycji(g:exp 64)(on:bool)(P:state 64 F->Prop)(s:state 64 F):=P s/\exists w,eval s g=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=on.
Lemma Ycjj g a b P Q S:Ycjf a(Ycji g true P)Q S ->Ycjf b(Ycji g false P)Q S ->Ycjf(If g a b)P Q S.
Proof.
intros(A&SA)(B&SB);split.
- intros s t H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
+apply(A s t);[split;[exact H|exists w;auto]|exact E].
+apply(B s t);[split;[exact H|exists w;auto]|exact E].
- intros s u addr e H R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst;destruct(negb _)eqn:On in Tail.
+eapply SA;[split;[exact H|eexists;split;eassumption]|exact Tail].
+eapply SB;[split;[exact H|eexists;split;eassumption]|exact Tail].
Qed.
Lemma Ycjk g b(P T Safe:state 64 F->Prop): (forall s w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->T(dec_clock s)) ->ordinary_with_bytes b=true ->Ycjf b T P Safe ->Ycjf(While g b)P P Safe.
Proof.
intros Enter Ordinary(Post&Obs).
assert(All:forall fuel(s:state 64 F),clock s=fuel ->P s -> (forall t,evaluate(While g b,s)=(None,t) ->P t) /\(forall u a e,reached(While g b)s(Store a e)u ->Safe u)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- H;split.
- intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as<-;exact H].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl].
assert(T0:T(dec_clock s))by(eapply Enter;[exact H|exact G|intro Eq;subst;discriminate On]).
destruct(evaluate(b,dec_clock s))as[[res|]v]eqn:Body;[pose proof(YfQ b Ordinary _ _ _ Body)as Fw;destruct res;try contradiction;discriminate E|].
apply(proj1(IH(clock v)ltac:(pose proof(evaluate_clock _ _ _ _ Body);cbn[clock dec_clock set_clock]in*;lia)v eq_refl(Post _ _ T0 Body))t E).
- intros u a e R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
+eapply Obs;[eapply Enter;eassumption|exact Tail].
+match goal with D:_=None \/_=Some panSem.Continue|-_=>destruct D as[->| ->]end.
*match goal with B:evaluate(b,dec_clock s)=(None,?z)|-_=>eapply(proj2(IH(clock z)ltac:(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in*;lia)z eq_refl(Post _ _(Enter _ _ H ltac:(eassumption)ltac:(eassumption))B)));exact Tail end.
*match goal with B:evaluate(b,_)=_|-_=>exact(False_rect _(YfQ b Ordinary _ _ _ B))end. }
split;intros;eapply(proj1(All _ _ eq_refl ltac:(eassumption))) ||eapply(proj2(All _ _ eq_refl ltac:(eassumption)));eassumption.
Qed.
End Stores.
End QaVe.
Module QaVf.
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
Open Scope N_scope.
Import QaVe Qav QN QT QJ QbE QaB Qbo.
Definition Ycjl(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition Ycjm(f:mlstring):=bool_decide(f=strlit "nlz32" \/f=strlit "div64by32").
Example divider_reads_closed:forallb(YaG Ycjl Ycjm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Bind.
Context {F:Type}.
Lemma Ycjn p(P Q S:state 64 F->Prop):excludes_site Ycjl Ycjm p=true -> (forall s,P s ->code s=Yi) ->(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) ->Ycjf p P Q S.
Proof.
intros Ex C H;split;[exact H|intros s t a e Init R;pose proof(YaS _ _ divider_reads_closed _ _ _ _(C s Init)Ex R);discriminate].
Qed.
Lemma Ycjo a e(P Q S:state 64 F->Prop): (forall s,P s ->S s) ->(forall s t,P s ->evaluate(Store a e,s)=(None,t) ->Q t) ->Ycjf(Store a e)P Q S.
Proof.
intros Good Post;split;[exact Post|intros s t x y Init R;destruct(Ya4 _ _ _ _ R)as[(_& ->)|(b&u&Edge&_)];[apply Good;exact Init|inversion Edge]].
Qed.
Lemma Ycjp key sh e b(P T U Q S:state 64 F->Prop): (forall s v,P s ->eval s e=Some v ->T(set_var key v s)) ->Ycjf b T U S -> (forall s t,P s ->U t ->Q(YcU s t key)) ->Ycjf(Dec key sh e b)P Q S.
Proof.
intros Enter(Post&Obs)Leave;split.
- intros s t H E;destruct(YdV _ _ _ _ _ _ E)as(v&u&A&Run& ->);eauto.
- intros s t a rhs H R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Lemma Ycjq key sh f args b(P T U Q S:state 64 F->Prop):Ycjm f=true -> (forall s,P s ->code s=Yi) -> (forall s vs pc ls rt v z,P s ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->T(set_var key v(set_locals(locals s)z))) ->Ycjf b T U S ->(forall s t,P s ->U t ->Q(YcU s t key)) ->Ycjf(DecCall key sh f args b)P Q S.
Proof.
intros Leaf C Enter(Post&Obs)Leave;split.
- intros s t H E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Run& ->).
apply(Leave s u H);apply(Post _ _(Enter _ _ _ _ _ _ _ H Look Call)Run).
- intros s t a rhs H R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
+match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ divider_reads_closed _ _ _ _ _ _(C s H)A Leaf)as Ex end.
pose proof(YaS _ _ divider_reads_closed _ _ _ _(YfB _ _ _ _(C s H)Edge)Ex Tail);discriminate.
+match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>destruct A as(vs&_&Look&_)end.
eapply Obs;[eapply Enter;eassumption|exact Tail].
Qed.
End Bind.
End QaVf.
Module QaVg.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qc4 Qak ProtectedGlobal Qco QaN Qaz.
Import extra.
Import Parameters.
Import Qak Qbz Qaa QaH6 Qa39 Q1z QaVf.
Definition Ycjr f:=Yc0U f&&negb(bool_decide(f=strlit "precheck_host_ssz_header")).
Definition Ycjs(a:exp 64):option(word 64):=match a with|Var Global k=>if bool_decide(k=strlit "ssz_offs")then Some(n2w 0)else None|Op Add[Var Global k;Const n]=>if bool_decide(k=strlit "ssz_offs")then Some n else None|_=>None end.
Lemma Ycjt {F}(u:state 64 F)a dst base off:Ycjs a=Some off ->FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord base) ->eval u a=Some(ValWord dst) ->dst=(base+off)%w.
Proof.
intros K P A;unfold Ycjs in K;repeat first[discriminate K|match type of K with context[if bool_decide ?X then _ else _]=>destruct(bool_decide X)eqn:X0 in K;[apply bool_decide_spec in X0;subst|discriminate K]end|match type of K with context[match ?x with _=>_ end]=>destruct x end];injection K as<-;cbn[eval lookup_kvar extra.OPT_MMAP]in A;rewrite P in A;cbn[ValWord]in A;injection A as<-;try reflexivity;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ycju(p:prog 64):=match p with|Store a _=>match Ycjs a with Some n=>negb(existsb(fun off=>bool_decide(n=n2w off))[0;8;16;24])|None=>true end|StoreByte _ _=>true|_=>false end.
Example precheck_store_checks:forallb(YaG Ycjl Ycjr)(functions guestAst)=true/\ scalar_store_scope Ycjl Ycjr FEMPTY Yacf=true/\ forallb(YaG Ycju Yc0U)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ycjv {F}(s t:state 64 F)scratch addr r:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->evaluate(Yacf,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct precheck_store_checks as(W&Typed&Safe).
refine(YhB Yacf s addr C _(Yacf,s)(reached_root _ _)eq_refl r t Run).
split.
- intros a rhs u dst val At A V.
destruct(YL0 Ycjl Ycjr W Yacf FEMPTY Typed s u a rhs C ltac:(intros k sh Bad;discriminate Bad)At eq_refl val V)as(w& ->).
pose proof(YaS _ _ Safe Yacf s(Store a rhs)u C eq_refl At)as Good.
cbn[Ycju]in Good;destruct(Ycjs a)as[n|]eqn:Slot;[|discriminate];apply Bool.negb_false_iff in Good;apply existsb_exists in Good as(off&In&Same);apply bool_decide_spec in Same;subst n.
pose proof(proj2(Yaj _ _(Yc0V(strlit "ssz_offs"))Yacf s _ u C eq_refl At))as G.
assert(P:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
assert(D:dst=(scratch+n2w off)%w).
{ exact(Ycjt u a dst scratch _ Slot P A). }
subst dst;cbn[flatten misses_words];split;[|exact I];intro Eq;apply(f_equal w2n)in Eq;assert(off<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia);rewrite Yo in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a rhs u dst At;pose proof(YaS _ _ Safe Yacf s(StoreByte a rhs)u C eq_refl At);discriminate.
Qed.
Import Qa1 Qa31 QfZ Qa00 Qab.
Theorem Ycjw {F}(s t:state 64 F)scratch addr:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n addr ->evaluate(Yacm,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&u&Args&L&Body&_& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C precheck_lookup L)as ->.
rewrite pre_shape in Body;destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&fin& [= <-] &Main& ->).
lazymatch type of Main with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdE _ _ entry fin ret(YaMu _ _ _)Main)as(after&Read&Tail).
pose proof(Yaws _ _ _ _ _ _ _ Read)as Mem.
pose proof(Yap _ _(Yc0V(strlit "ssz_offs"))(Yaaf,entry)C eq_refl _ _ Read)as G.
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C)).
assert(P:FLOOKUP(globals after)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
change(memory fin addr=memory s addr);transitivity(memory after addr);[|rewrite Mem;reflexivity].
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(pre_guard,after))as[o z]eqn:Guard.
pose proof(YDy(@memory 64 F) (fun _=>false)ltac:(intros f Bad;discriminate Bad)pre_guard eq_refl _ _ _ Ca Guard)as Mz.
pose proof(Yap _ _(Yc0V(strlit "ssz_offs"))(pre_guard,after)Ca eq_refl _ _ Guard)as Gz.
change(memory z=memory after)in Mz;destruct o;[injection Tail as _<-;now rewrite Mz|].
rewrite(Ycjv z fin scratch addr _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Ca) (eq_trans Gz P)Low Tail),Mz;reflexivity.
Qed.
End QaVg.
Module QaVh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaHg QaGm QaHi QaH6.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
End QaVh.
Module QaVi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaEU QaET Qpi Qn8 QaEG QwM QgH QaK QQ Qad QN QT QU Qbc Qgx Qow Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycjx {F}(s:state 64 F)tab keys nodes order cap rows owns:=YKO s tab keys nodes order cap rows/\ (rows=0 \/YhL s tab(n2w 256)owns).
Lemma Ycjy {F}(s:state 64 F)tab keys nodes order cap pos next:Yws s tab keys nodes order 32 32 cap pos next ->Yao s tab 40 nodes/\Yao s tab 64 next.
Proof.
intros((Layout&Header) &_).
destruct Layout as(_&_&_&_&_&_&_&_&N&_&_).
split;[exact N|apply Header;auto].
Qed.
Lemma Ycjz {F}(s:state 64 F)tab keys nodes order cap pos next owns:Yws s tab keys nodes order 32 32 cap pos next ->YhL s tab(n2w 256)owns ->Yuz s nodes(n2w 256)next owns.
Proof.
intros Ready(got_nodes&got_next&N&V&Own).
destruct(Ycjy _ _ _ _ _ _ _ _ Ready)as(OldNodes&OldNext).
destruct N as[_ EqN];rewrite(proj2 OldNodes)in EqN;injection EqN as<-.
destruct V as[_ EqV];rewrite(proj2 OldNext)in EqV;injection EqV as<-.
exact Own.
Qed.
Theorem Yck0 {F}(s:state 64 F)tab keys nodes order cap rows owns:Ycjx s tab keys nodes order cap rows owns ->Yp6 s tab owns.
Proof.
intros[EmptyOrReady Registered];destruct EmptyOrReady as[(_&Empty&_)|(pos&next&Ready&Count&_)].
- left;exact Empty.
- right;destruct Registered as[->|Registered];[lia|].
exact(YbmL s tab keys nodes order 32 32 cap pos next owns Ready(Ycjz s tab keys nodes order cap pos next owns Ready Registered)).
Qed.
Theorem Yck1 {F}(s t:state 64 F)tab hp keys nodes order cap rows total key value ret owns:Ycjx s tab keys nodes order cap rows owns ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YAQ tab order cap key 32 ->w2n key+32<=dimword 64 ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->owns value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ycjx t tab keys nodes order cap(rows+1)owns/\ forall cell,Y3R tab order cap cell ->memory t cell=memory s cell.
Proof.
intros[Index Registered]Row Cap Fit SeparatedRanges KeyFit Hp End Low Al Ao Arrays M T K V New Run.
destruct(Ybmi s t tab keys nodes order cap rows total key(panSem.Word value)ret Index Row Cap Fit SeparatedRanges KeyFit M T V K Run)as(After&Keep).
split;[split;[exact After|right]|exact Keep].
destruct Index as[(Zero&Empty&Layout)|(pos&next&Ready&Count&Frontier)].
- subst rows.
destruct After as[(Impossible&_)|(pos&next&Ready&P&Next)];[discriminate Impossible|].
destruct(Ycjy t tab keys nodes order cap pos next Ready)as(Nodes&Frontier).
exists nodes,next;split;[exact Nodes|split;[exact Frontier|]].
pose proof(Yblx s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap(panSem.Word value)ret M T V Empty(proj2 Layout)ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)(proj1 Layout)Run)as Stored.
intros i v Bound _ Value.
assert(Id:i=n2w 1).
{ rewrite<-(n2w_w2n i);f_equal;lia. }
unfold YfR in Value;rewrite Id,Stored in Value;injection Value as<-;exact New.
- destruct Registered as[->|Registered];[lia|].
exact(Ybmb s t tab hp keys nodes order pos 32 32 cap next value key ret owns Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp End Low Al Ao Arrays M T V K(or_intror eq_refl) (Ycjz s tab keys nodes order cap pos next owns Ready Registered)New Run).
Qed.
End QaVi.
Module QaVj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaVi QaEX Qpi QaK QeU Qaa QZ Qow Qae Qgx QQ Qad QT QU Qaz QN QaY Qa0B Qjc QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yck2 {F}(s t:state 64 F)tab keys nodes order cap rows owns:Ycjx s tab keys nodes order cap rows owns ->2*rows<=cap ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->memory t a=memory s a) ->Ycjx t tab keys nodes order cap rows owns.
Proof.
intros[Index Registered]Count D B Keep.
split;[exact(Ybmr s t tab keys nodes order cap rows Index D B Keep)|].
destruct Index as[(Zero&_&_)|(pos&next&Ready&P&Next)];[left;exact Zero|].
destruct Registered as[->|Registered];[lia|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head&Array&Tail).
assert(Slots:forall i w,i<88 ->Yao s tab i w ->Yao t tab i w).
{ intros i w Low[Domain Cell];split;[rewrite D;exact Domain|].
unfold Yj in*;rewrite Keep;[exact Cell|].
rewrite Yo by(pose proof(w2n_lt order);lia);lia. }
destruct(Ycjy s tab keys nodes order cap pos next Ready)as(OldNodes&OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(YbmM s t nodes nodes _ next _(Ycjz s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane;apply Keep.
assert(G:w2n(nodes:word 64)+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(Yr4 nodes i(n2w(8*lane))cap G)by(try lia;destruct Lane as[->| ->];vm_compute;reflexivity).
lia.
Qed.
Theorem Yck3 {F}(s t:state 64 F)tab hp keys nodes order cap rows total key value tab_expr key_expr val_expr owns:Ycjx s tab keys nodes order cap rows owns ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YAQ tab order cap key 32 ->w2n key+32<=dimword 64 ->Yn s hp ->w2n hp<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->mapped s ->eval s tab_expr=Some(ValWord tab) ->eval s key_expr=Some(ValWord key) ->eval s val_expr=Some(ValWord value) ->owns value ->evaluate(discard "htab_set"[tab_expr;key_expr;val_expr],s)=(None,t) ->Ycjx t tab keys nodes order cap(rows+1)owns/\ YaK(w2n order+(cap+1)*8)(globals t) /\ (forall a,Y3R tab order cap a ->memory t a=memory s a).
Proof.
intros Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M T K V New Run.
destruct(YbM _ _ _ _ _ Run I)as(args&body&ls&shape&ret&u&Args&Lookup&E&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M),(proj1(proj2 database_declarations))in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yck1 entry u tab hp keys nodes order cap rows total key value ret owns Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M eq_refl eq_refl eq_refl New E)as(After&Keep).
split;[exact After|split;[|exact Keep]].
exact(YHv(w2n order+(cap+1)*8)entry u _ M(ex_intro _ hp(conj Hp(conj Arrays Limit)))E I).
Qed.
Import QaEc QaEY QhI Qc8 Qa2 QbB QaZ QxW.
Definition Yck4 arr count(addr:word 64):Prop:=exists i,i<count/\addr=Yn3 arr(n2w i).
Theorem Yck5 {F}(s t:state 64 F)tab keys nodes order cap rows total arr st pad out:Ycjx s tab keys nodes order cap rows(Yck4 arr total) ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YaK(w2n order+(cap+1)*8)(globals s) ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->evaluate(snd YG5,s)=(None,t) ->Ycjx t tab keys nodes order cap(rows+1)(Yck4 arr total) /\ YaK(w2n order+(cap+1)*8)(globals t) /\ forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros Index Row Room Cap(hp&Hp&Before&End)Low An Ao M T Arr I St Pad Out As Ap S P O Run.
rewrite db_row_shape in Run.
destruct(Ya1 _ _ _ _ Run)as(mid&Hash&Rest).
destruct(Ya1 _ _ _ _ Rest)as(u&Put&Advance).
destruct(YbM _ _ _ _ _ Hash Logic.I)as(args&body&ls&shape&rv&hashed&Args&_&_&_&Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(Yhi _ _ _ L)as(n& ->).
destruct(evaluate_invariants _ _ _ _ Hash)as(D&_&B&_).
assert(HashOwned:Ycjx mid tab keys nodes order cap rows(Yck4 arr total)).
{ apply(Yck2 s mid tab keys nodes order cap rows _ Index ltac:(lia)D B).
intros a Above;exact(Ybms s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash). }
pose proof(f_equal(@locals 64 F)Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbP(strlit "mpt_hash_scratch")_(YbL(strlit "mpt_hash_scratch")6)Ybn0 eq_refl s mid _(proj1 M)Hash);exact Out. }
assert(Heap:Yn mid hp).
{ unfold Yn;rewrite(YbP(strlit "heap_ptr")_(YbL(strlit "heap_ptr")6)Ybn0 eq_refl s mid _(proj1 M)Hash);exact Hp. }
assert(RowValue:eval mid Ybmz=Some(ValWord(Yn3 arr(n2w rows)))).
{ apply Yvc;unfold Ya;rewrite LocalsSame;assumption. }
assert(Own:Yck4 arr total(Yn3 arr(n2w rows)))by(exists rows;auto).
pose proof(w2n_lt tab)as Limit.
destruct(Yck3 mid u tab hp keys nodes order cap rows total out(Yn3 arr(n2w rows))(Var Local(strlit "t"))db_key Ybmz _ HashOwned Row Room Cap ltac:(right;lia)ltac:(lia)Heap End Low An Ao Before(YI _ _ _ _ Hash M)ltac:(cbn[eval];rewrite LocalsSame;exact T)Key RowValue Own Put)as(New&HeapU&Outside).
destruct(YcZ _ _ _ _ Advance)as(updated&_& ->).
split;[exact New|split;[exact HeapU|]].
intros a S0 P0 O0 A;change(memory u a=memory s a);rewrite(Outside a(or_introl A)).
exact(Ybms s mid db_src db_len db_key st pad out n a(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End QaVj.
Module QaVk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaVi QaVj QaVT QaS QFf QgH QaEV QaK Qaa Qae Qdg QZ Qbb Qpi QeU.
Open Scope N_scope.
Definition Yqw {F}(s:state 64 F)tab arr n lo hi:Prop:=exists keys nodes order cap,Ycjx s tab keys nodes order cap n(Yck4 arr n) /\ 2*n<=cap/\YaK(w2n order+(cap+1)*8)(globals s) /\ YGk s arr n lo hi.
Lemma Yck6 {F}(s:state 64 F)tab arr n lo hi:Yqw s tab arr n lo hi ->Yciw s tab arr n lo hi.
Proof.
intros(keys&nodes&order&cap&Index&_&_&Rows).
split;[exact(Yck0 s tab keys nodes order cap n _ Index)|exact Rows].
Qed.
Local Lemma Yck7 {F}(s t:state 64 F)tab keys nodes order cap pos next(bound:word 64):Yws s tab keys nodes order 32 32 cap pos next ->w2n order+(cap+1)*8<=w2n bound ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->Yws t tab keys nodes order 32 32 cap pos next.
Proof.
intros Ready Hi Dom Endian Keep.
set(bridge:=set_memory(fun a=>if w2n a+8<=?w2n bound then memory s a else memory t a)s).
assert(First:YdS s bridge(w2n bound)(dimword 64-w2n bound)).
{ intros a[Below|Above];unfold bridge;cbn[set_memory memory].
- rewrite(proj2(N.leb_le _ _)Below);reflexivity.
- pose proof(w2n_lt a);pose proof(w2n_lt bound);lia. }
assert(R:Yws bridge tab keys nodes order 32 32 cap pos next).
{ exact(Ybmk s bridge tab keys nodes order 32 32 cap pos next bound(dimword 64-w2n bound)Ready Hi First eq_refl eq_refl). }
apply(Ybmj bridge t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)R).
- right;change(0+w2n tab<=w2n tab);lia.
- intros a[Impossible|Above];[change(w2n a+8<=0)in Impossible;lia|].
unfold bridge;cbn[set_memory memory].
destruct(N.leb_spec(w2n a+8)(w2n bound))as[Below|];[apply Keep;[exact Above|exact Below]|reflexivity].
- exact Dom.
- exact Endian.
Qed.
Theorem Yck8 {F}(s t:state 64 F)tab keys nodes order cap n owns(bound:word 64):Ycjx s tab keys nodes order cap n owns ->w2n order+(cap+1)*8<=w2n bound ->2*n<=cap ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->Ycjx t tab keys nodes order cap n owns.
Proof.
intros[Index Registered]Hi Count Dom Endian Keep.
destruct Index as[(Zero&Empty&Layout)|(pos&next&Ready&Sized)].
- split;[left|left;exact Zero].
destruct(proj1(proj1 Layout))as(Head&Node&Tail).
assert(Header:forall off,off<88 ->Yj t tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt bound);lia);lia. }
split;[exact Zero|split;[unfold Yej;rewrite Header by lia;exact Empty|]].
apply(Ybc9 s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Layout].
intros off w Small _(D&V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- split.
+right;exists pos,next;split;[eapply Yck7;eassumption|exact Sized].
+destruct Registered as[->|Registered];[left;reflexivity|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head&Node&Tail).
assert(Slots:forall i w,i<88 ->Yao s tab i w ->Yao t tab i w).
{ intros i w Low[Domain Cell];split;[rewrite Dom;exact Domain|].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt bound);lia);lia. }
destruct(Ycjy s tab keys nodes order cap pos next Ready)as(OldNodes&OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(YbmM s t nodes nodes _ next _(Ycjz s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt bound);lia).
assert(IndexBound:w2n i<=cap)by lia.
apply Keep;destruct Lane as[->| ->];rewrite(Yr4 _ _ _ _ Fit IndexBound)by reflexivity.
all:change(8*1)with 8;change(8*3)with 24.
all:change(w2n(n2w 8:word 64))with 8;change(w2n(n2w 24:word 64))with 24.
all:lia.
Qed.
Theorem Yck9 {F}(s t:state 64 F)tab arr n lo hi(bound:word 64):Yqw s tab arr n lo hi ->Yn s bound ->YaK(w2n bound)(globals t) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->YGk t arr n lo hi ->Yqw t tab arr n lo hi.
Proof.
intros(keys&nodes&order&cap&Index&Count& (old&Old&Extent) &_)Hp(frontier&Frontier&Next)Dom Endian Keep Rows.
unfold Yn in Hp;rewrite Hp in Old;injection Old as<-.
exists keys,nodes,order,cap;split.
- exact(Yck8 s t tab keys nodes order cap n _ bound Index(proj1 Extent)Count Dom Endian Keep).
- split;[exact Count|split;[|exact Rows]].
exists frontier;split;[exact Frontier|lia].
Qed.
End QaVk.
Module QaVl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaVi QaVj QaVT QaEa QaEY QxW Qaa QU QcZ QQ QN QT QaS Qa2 QdM QdB QrT QaVk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YckA {F}(s t:state 64 F) (arr tab:word 64)count lo hi:w2n arr+16*count<=w2n tab ->YGk s arr count lo hi -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->YGk t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p&n&Cell&Span).
exists p,n;split;[|exact Span].
destruct(Cell)as[P N];unfold descriptor.
assert(Range0:w2n(Yn3 arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(YAB arr i 8));apply Yo;pose proof(w2n_lt tab);lia. }
assert(Range8:w2n(Yn3 arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(YAB arr i 8)),Yo by(pose proof(w2n_lt tab);lia);lia. }
split.
- rewrite Keep;[exact P|rewrite Range0;lia|rewrite Range0;lia].
- rewrite Keep;[exact N|rewrite Range8;lia|rewrite Range8;lia].
Qed.
Theorem YckB {F}(s t:state 64 F)tab keys nodes order cap count arr st pad out lo hi:mapped s ->Ycjx s tab keys nodes order cap 0(Yck4 arr(w2n count)) ->YaK(w2n order+(cap+1)*8)(globals s) ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")count ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<w2n count ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->YGk s arr(w2n count)lo hi ->evaluate(row_loop,s)=(None,t) ->Yqw t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao Zero N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
set(owns:=Yck4 arr(w2n count))in*.
set(Inv:=fun(z:state 64 F)i=>mapped z/\Ycjx z tab keys nodes order cap i owns/\ YaK(w2n order+(cap+1)*8)(globals z) /\ Ya z(strlit "i")(n2w i) /\Ya z(strlit "n")count/\ Ya z(strlit "t")tab/\Ya z(strlit "slice_arr")arr/\ FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YGk z arr(w2n count)lo hi).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
assert(Loop:forall z u i,Inv z i ->i<=w2n count ->evaluate(row_loop,z)=(None,u) ->Yqw u tab arr(w2n count)lo hi).
{ intros z;remember(clock z)as fuel;revert z Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z ->u i(Map&Idx&H&Ix&Nn&Tz&Az&Ks&Kp&Ko&Descs)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst YG5))as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Clock in E;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YG5,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfQ(snd YG5)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n count).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Q;subst v;discriminate On))as(j&n&J&W&Hlt).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as<-;injection W as<-.
rewrite w2n_n2w,N.mod_small in Hlt by(pose proof(w2n_lt count);lia);exact Hlt. }
destruct(SeparatedRanges ltac:(lia))as(S&P&O).
destruct(Yck5(dec_clock z)mid tab keys nodes order cap i(w2n count)arr st pad out Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next&HeapMid&Keep).
pose proof(evaluate_clock _ _ _ _ R)as ClockBound;change(clock mid<=clock z-1)in ClockBound.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj Next(conj HeapMid(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))).
+exact(YI _ _ _ _ R Map).
+pose proof(YhZ(strlit "i")(snd YG5)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
+pose proof(YhZ(strlit "n")(snd YG5)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+pose proof(YhZ(strlit "t")(snd YG5)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+pose proof(YhZ(strlit "slice_arr")(snd YG5)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+rewrite(YbP _ _(YbL(strlit "keccak_st")6)(snd YG5)eq_refl(dec_clock z)mid None(proj1 Map)R);exact Ks.
+rewrite(YbP _ _(YbL(strlit "keccak_pad")6)(snd YG5)eq_refl(dec_clock z)mid None(proj1 Map)R);exact Kp.
+rewrite(YbP _ _(YbL(strlit "mpt_hash_scratch")6)(snd YG5)eq_refl(dec_clock z)mid None(proj1 Map)R);exact Ko.
+apply(YckA z mid arr tab(w2n count)lo hi Fits Descs).
intros a A Before;apply Keep;lia.
- injection E as<-.
assert(Finished:i=w2n count).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YP7 z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X.
change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as<-;injection Y as<-.
rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt count);lia);lia. }
subst i;exists keys,nodes,order,cap;split;[exact Idx|split;[lia|exact(conj H Descs)]]. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End QaVl.
Module QaVm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaVb QaGi QfZ Qa01 QMc QaH6 QaHC QaHD QaHB Qaw Qw4 Qkj QaF2 Qbo QJ QaD QaZ Qaa QaS QaVT Qad Qae QU QN QT QQ QG QaH3 Qa39 Qpq Qac QaHA Qah QvI Qv3 QrZ Qlv Qdc QaVl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Definition YckC {F}(s:state 64 F)(si arr:word 64)count lo:Prop:=count<1073741824/\ memory s(si+n2w 40)%w=panSem.Word arr/\ memory s(si+n2w 48)%w=panSem.Word(n2w count) /\ YGk s arr count lo(w2n si) /\ (0<count ->w2n si+96<=w2n arr).
Definition YckD {F}(s:state 64 F)(si:word 64)lo:Prop:=exists arr count,YckC s si arr count lo/\ YaK(w2n arr+16*count)(globals s).
Lemma YckE {F}(s t:state 64 F)(si arr fin:word 64)count lo:w2n si+56<=w2n fin ->w2n arr+16*count<=w2n fin -> (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory s a) ->YckC s si arr count lo ->YckC t si arr count lo.
Proof.
intros Span Extent Keep(Small&A&N&Rows&Lower).
unfold YckC.
assert(Offset:forall off,off<=48 ->w2n(si+n2w off)%w=w2n si+off)by(intros;apply Yo;pose proof(w2n_lt fin);lia).
rewrite !Keep by(rewrite Offset by lia;lia).
repeat split;try assumption.
destruct(N.eq_dec count 0)as[->|Positive];[intros i I;lia|].
apply(YckA s t arr fin count lo(w2n si)Extent Rows).
intros a At Fit;apply Keep;[specialize(Lower ltac:(lia));lia|exact Fit].
Qed.
Local Lemma YckF {F}(s t:state 64 F)fn args ret:evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)fn vs=Some(body,(ls,sh)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Local Theorem YckG input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start Y1p s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Y1p,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in ret=ValWord si/\YckD t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Run)as(args&body&ls&shape&val&z&last& [= <-] &Look&_&Call&_&Cont&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look.
pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz5 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&NewHeap&Bytes&Ceiling&NewScratch)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after_read:=st)in*end.
pose proof(proj1(path_mapped _ _ _ _ M Cont))as Code.
destruct(YckF _ _ _ _ _ Tail)as(vs&body' &ls' &sh' &finish&Args&Lookup&Read& ->).
assert(Actual:vs=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun x=>match x with Some v=>v|None=>[]end)(eq_sym Args))).
subst vs.
assert(CallEntry:QJ.entry_call after_read(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]body' ls' sh').
{ eexists;split;[exact Args|split;[exact Lookup|]].
intro Zero;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite Args,Lookup,Zero in Tail;discriminate Tail. }
assert(Visit:reached QG.entry_call start body' (set_locals ls'(dec_clock after_read))).
{ eapply reached_child;[exact Cont|eapply called_run;exact CallEntry]. }
assert(Decoder:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decoder in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as BP LS RT;subst body' ls' sh'|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
change(YAE input)with(w2n(n2w(LENGTH input):word 64))in Bytes.
assert(P:Ya entry(strlit "p")base)by reflexivity.
assert(N:Ya entry(strlit "len")(n2w(LENGTH input)))by reflexivity.
change(w2n si<=2952790016)in Ceiling.
destruct(Ycjb start entry finish base(n2w(LENGTH input))si scratch si(w2n base)ret M Visit NewHeap ltac:(lia)Ceiling ltac:(change(FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch));rewrite NewScratch;exact Sc) (N.le_refl _)ltac:(lia)ltac:(change(w2n si<=4294967296);lia)P N Read)as(Out&arr&count&Small&A&B&Rows&Older&Alloc).
split;[exact Out|exists arr,count].
exact(conj(conj Small(conj A(conj B(conj Rows Older))))Alloc).
Qed.
Local Theorem YckH input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yh guestFn_decode_host_input,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in ret=ValWord si/\YckD t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(YaE Yacm Y1p s t ret eq_refl Run)as(u&Pre&Tail).
assert(Visit:reached QG.entry_call start Y1p u)by(eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s u Map(conj Oracle Host)Pre)as(O&H).
pose proof(Yc0W s u(strlit "heap_ptr") (proj1 Map)Pre)as Heap.
pose proof(Yc0W s u(strlit "ssz_offs") (proj1 Map)Pre)as Scratch.
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(YckG input start u t base scratch ret M Visit ltac:(unfold Yn;rewrite Heap;exact Hp)ltac:(rewrite Scratch;exact Sc)Low Fit Al O H(eq_trans Shared Dom)Tail).
Qed.
Local Theorem YckI input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\YckD t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
unfold YgX in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[pc[ls shape]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Call;[destruct exit|];try lazymatch type of Run with(Some _,_)=(None,_)=>discriminate Run end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input")[]pc ls shape)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Call with evaluate(_,?en)=_=>assert(Visit:reached QG.entry_call start pc en)by(eapply reached_child;[exact At|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Call with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YckH input start en u base scratch rv M Visit Hp Sc Low Fit Al Oracle Host Dom Call)as(-> &Descs)end.
destruct(negb _)in Run;[discriminate Run|].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Descs].
- destruct(bool_decide _)in Run;[|discriminate Run].
destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_&&_)%bool in Run;[|discriminate Run].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact Run].
Qed.
Theorem YckJ input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base,Yn s base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\YckD t si(w2n base).
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by exact(eq_trans Ffi(YbrE _ _ _ D)).
exists base;split;[exact Hp|].
exact(YckI input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run).
Qed.
End QaVm.
Module QaVn.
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
Import Qao Qbb QaY Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QqX QaN Qva Qav Qbo QlJ Qlq QG Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QlJ QaS QoF Qfm Qe2 QF5 Qa8 Qlh Qel.
Example block_digit_init_exclusion:forallb(YaG YIV Ydu)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YckK {F} a b(s dest:state 64 F)p:code s=Yi ->YIV(Seq a b)=false ->excludes_site YIV Ydu a=true ->YIV p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _ block_digit_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YckL {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yh2=Some(ValWord(n2w 0)) ->YIV p=true ->reached QG.entry_call s p u ->exists ws,FLOOKUP(globals u)Yh2=Some(ValWord ws) /\YaK(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YcS0 Ygu _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YcS0 Yne _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YcS0 YnI _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(YckK(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(YckK(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(YckK Ybed _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y0L,a)=(None,e))by(unfold Y0L;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(Ybeh _ _ None Ma(YyQ entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yh2=Some(ValWord(n2w 0))).
{ rewrite(Ybei Y0L _ _(proj1 Ma)eq_refl Before), (Ybei Ygu entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybef e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split;[exact(Stable p u T6)|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed&_).
refine(YnV after_workspace f(w2n ws+640)Cf _ YIV(proj2 block_record_floor_checks)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaVn.
Module QaVo.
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
Import QT QN Qae Qad QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QlJ Qav QoF Qc4 QaS Qaq ProtectedGlobal QaN.
Import extra.
Import Parameters.
Import Qj3 Qlq Qbo QG QdV Qfm QaHB QaVI Qlh Qel Qa8.
Example workspace_excludes_decoder:List.forallb(YaG decode_mark Ydu)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YckM {F} b(s u:state 64 F)p:code s=Yi ->decode_mark p=true ->reached(Seq Ybed b)s p u ->exists t,evaluate(Ybed,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaS _ _ workspace_excludes_decoder Ybed _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem YckN {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call start p u ->exists ws,Yn(YcG start)ws/\FLOOKUP(globals u)Yh2=Some(ValWord ws) /\YaK(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ychv Ygu _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(Ychv Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ychv YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Ychv mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Ychv YDX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
pose proof(YI _ _ _ _ Mpt Md)as Me.
change(reached(Seq Ybed after_workspace)e p u)in T5.
destruct(YckM _ e u p(proj1 Me)Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y0L,a)=(None,e))by(unfold Y0L;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(Ybeh _ _ None Ma Aa Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yh2=Some(ValWord(n2w 0))).
{ rewrite(Ybei Y0L _ _(proj1 Ma)eq_refl Before),(Ybei Ygu entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybef e f ws(proj1 Me)H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split.
- unfold YcG;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YI _ _ _ _ Init Me)as Mf.
refine(YnV after_workspace f(w2n ws+640)(proj1 Mf)_ decode_mark(proj2 input_key_checks)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QaVo.
Module QaVp.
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
Import QN QT QU Qaa QaN QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaHf Qah Qaw QaHk Qag QaZ QaUn QaUo QaI1 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUp QaHi QaUs Qcm Qan Qas QaUx Qj3 Qag QaD QaVJ QaVD QaVK QaVL Qbg QdV QaHI QaVm QaVo Qlh.
Theorem YckO input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c p u ->Yd7 p=true ->exists si pl fin key b,reached attempt_body b p u/\mapped b/\YaK(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcG start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\Yche b pl fin/\Y7 b/\Yb5 b Yc2 Yc1 YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals(YcG start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824) /\ w2n si+96<=w2n fin/\ (forall digits,Yn(YcG start)digits ->w2n digits+640<=w2n si) /\ (exists lo arr count,sourceBase<=lo/\YckC b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ychx input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YcgO input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yci4 c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YcgR h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3N input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Ycgh start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc39 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAJ si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YciK _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(Ychf c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEy start d YgX M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(YgX,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaj _ _(proj1 mpt_scratch_checks)Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yap _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ycgu input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycgu input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yo;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YckN start d YgX M Base(YG6 _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yn in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(YckJ input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yn in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia. }
split;[|lia].
apply(YckE c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End QaVp.
Module QaVq.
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
Import QN QT QU QaN QJ QQ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaHK Qaj QQ QtE QaHM QhC Qas.
Import Parameters.
Import QaHR ProtectedGlobal.
Import alignment.
Import Qaj QaHV.
Theorem YckP {F}(s t:state 64 F)hp fp sp st pad a ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hp ->evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbA end_ fp sp/\memory t a=memory s a.
Proof.
intros M P O St Pad As Ap S B Low E;destruct(returning_header_count _ _ _ E)as(n&N&Cap).
destruct(Yc1n s t n hp ret(proj1 M)N(proj1 P) (proj1(proj2 O))E)as(b&last&Body&Mem&Hs&Hashes&Nb&Ph&_&Hroom&Droom&Limit&Cb&Db&Gb&End).
set(hashes:=Yac hp(n2w(w2n n*8+8)))in*;set(top:=Yac hashes(n2w(w2n n*32+32)))in*.
assert(Mb:mapped b)by(split;[exact Cb|rewrite Db;exact(proj2 M)]).
assert(Keep:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gb,!FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pb:YaH b top fp sp).
{ split;[exact Ph|];split;rewrite Keep by discriminate;apply P. }
assert(Ob:YbA top fp sp).
{ destruct O as(Base&Hi&Fp&Sp&Hsp&Ah&Af&Asp);change(w2n top<=scratchStart)in Limit.
repeat split;try assumption;try lia;apply aligned_align. }
assert(Nc:Ya b(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact Nb).
destruct(Yc29 b last hp hashes top fp sp(w2n n)st pad a ret Mb Pb Ob Hs Hashes Nc Cap ltac:(rewrite Keep by discriminate;exact St)ltac:(rewrite Keep by discriminate;exact Pad)As Ap S B Low Hroom Droom Body)as(fin&Grow&Pf&Of&Saved).
unfold Yx in End;injection End as Mt Gt.
exists fin;split;[lia|];split;[unfold YaH;rewrite Gt;exact Pf|];split;[exact Of|rewrite Mt,Saved,Mem;reflexivity].
Qed.
End QaVq.
Module QaVr.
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
Import QN QT QU QaN Qbc QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKd Qw4 QaHK QQ QtE QaHM QhC QaD Qas.
Import Parameters.
Import QaD ProtectedGlobal.
Import alignment.
Import QaHJ QaHK QaVq QaS QlJ Qag.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys:keeps_key(strlit "keccak_st")YUR headers_body&&keeps_key(strlit "keccak_pad")YUR headers_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:mapped s ->Y7 s ->YaK(N.max(w2n si+96)(w2n pl+136))(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached QaHJ.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\Y7 v/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\ YaK(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O) (other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YckP en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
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
split;[exact(eq_trans(Yap _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yap _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QaVr.
Module QaVs.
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
Import QN QT QU QaN Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qw4 Qbo QaHI QZ Qc8 QUo QaHJ QrT.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers") [Ykf(strlit "si")72;Ykf(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Import QaVK Qbg QaHK QaHJ.
Lemma YckQ {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->Yd7 p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(Yhi _ _ _ H)as(ptr& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaT|apply Yat;[discriminate|exact Si]]].
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya4 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
Theorem YckR {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->Yd7 p=true ->exists arr n en mid ret,Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykf(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhi _ _ _ A)as(arr& ->);destruct(Yhi _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)A)|].
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QaVs.
Module QaVt.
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
Import QN QT QU QaN Qbc QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaHK QQ QtE QaHM QhC QaD Qas.
Import Parameters.
Import QaD ProtectedGlobal.
Import alignment.
Import QaHJ QaHK QaVq QlJ Qag.
Local Opaque guestAst evaluate functions.
Import QaVr Qj3 QaVs Qbg QaNK.
Theorem YckS {F}(s u:state 64 F)p si pl high st pad out:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->reached QaHJ.attempt_validation s p u ->Yd7 p=true ->exists v,reached QaHK.headers_after v p u/\mapped v/\Yse v high st pad out/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp&fp&sp&P&O) & (other&Ptr&Floor&Cap) &St&Pad&Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YckR s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YckP en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
split;[etransitivity;[exact(Yap _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yap _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yap _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End QaVt.
Module QaVu.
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
Import QN QT QU Qaa QaN QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QaHf Qah Qaw QaHk Qag QaZ QaUn QaUo QaI1 QKd QaS.
Local Opaque guestAst evaluate_decls.
Import QaUp QaHi QaUs Qcm Qan Qas.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX d ->evaluate(YgX,d)=(None,c) ->reached Yom c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists t,reached Ya1l t p u/\mapped t/\Y7 t/\Yb5 t Yc2 Yc1 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaK(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YcgO input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaK(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaj _ _ Post Yom c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YcgR h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YcgP _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3N input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaK(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YcgT h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Ycgh start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc39 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yo in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAJ si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End QaVu.
Module QaVv.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkj Qw4 QaHI.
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
Lemma forwards_verify_call:forwards_attempt_input Ya1l.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One); [vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End QaVv.
Module QaVw.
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
Import QN QT QU QaN QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qad Qae.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qkj QKd QaHz QaS.
Local Opaque guestAst evaluate_decls.
Import Qan Qas QaVu QaVv QaHJ QaHK QaVr.
Theorem installed_after_headers input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base v,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached headers_after v p u/\mapped v/\Y7 v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaK(N.max(w2n si+96)(w2n pl+136))(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc2) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc1) /\ w2n YG<=w2n si<=w2n pl/\ exists d c,reached QG.entry_call(set_clock k s0)YgX d/\evaluate(YgX,d)=(None,c) /\Yn d base/\ (forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(t&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y7 b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaK(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc2 Yc1 Mb Ab Fb Siv Plb Ob ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc2));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc1));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End QaVw.
Module QaVx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QaH Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIY QJ QaJA.
Lemma YckT {F} keys:forall off tail(s t:state 64 F)scratch(v:string->word 64)ret,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> (forall k,In k keys ->Ya s(strlit k)(v k)) ->w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\globals u=globals s/\scratch_values(memory u)scratch off(map v keys) /\ (forall a,w2n a<w2n scratch+off \/w2n scratch+off+8*N.of_nat(List.length keys)<=w2n a ->memory u a=memory s a) /\ (forall root start,reached root start(store_payload_offsets off keys tail)s ->reached root start tail u) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(YcY _ _ _ _ _ _ E)as(b&Put&Run).
destruct(YbS s b _(loc k)_(v k) (Yc6e s scratch off G)(L k(or_introl eq_refl))Put)as(_&W&Other).
destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G)ltac:(intros key K;unfold Ya;rewrite Loc;apply L;right;exact K)ltac:(lia)Run)as(u&Lu&Gu&Fields&Prev&Site&Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off)by(apply Yo;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by(left;lia);exact W|exact Fields]|].
split;[|split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body]].
intros a B;cbn[List.length]in B;rewrite Nat2N.inj_succ in B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n)in Eq;lia.
Qed.
End QaVx.
Module QaVy.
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
Import QN QT QU QaN QJ QQ Qbf QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJB QaGc QaGb QaD Qbf Qac Qaz QaJC QaVx.
Theorem YckU {F}(start s t:state 64 F)scratch lo vh rq len ret:mapped start ->reached QG.entry_call start Ybyo s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->evaluate(Ybyo,s)=(Some(panSem.Return ret),t) ->exists b,reached QG.entry_call start YYi b/\evaluate(YYi,b)=(Some(panSem.Return ret),t) /\ locals b=locals s/\globals b=globals s/\w2n lo<=w2n vh/\w2n vh<=w2n rq/\w2n rq<=w2n len/\(forall addr,w2n scratch+24<=w2n addr ->memory b addr=memory s addr).
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite Yc9J in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl")then lo else if bool_decide(k="o_vh")then vh else rq).
assert(V:forall k,In k Yc9I ->Ya s(strlit k)(v k))by(intros k[<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(YckT Yc9I 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia)E)as(c&Lc&Gc& (E0&E1&E2&_) &Keep&Path&Run).
destruct(YaE Ybyr YYi _ _ _ eq_refl Run)as(b&Check&Body).
pose proof(Path _ _ Site)as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc))as C.
assert(R:reached QG.entry_call start YYi b)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc9H c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc)ltac:(unfold Ya;rewrite Lc;exact Len)E0 E1 E2 Check)as(A&B&D).
pose proof(YdA _(Yb2 5)Ybyr eq_refl c b _ C Check)as Clean.
assert(Lb:locals b=locals c)by(destruct(YbM _ _ _ _ _ Check Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|];split;[exact A|];split;[exact B|];split;[exact D|].
intros addr High;rewrite(f_equal fst Clean:memory b=memory c);apply Keep;right;change(w2n scratch+0+24<=w2n addr);lia.
Qed.
End QaVy.
Module QaVz.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qg1 Qec QaN QJ QN QT Qgv QaH QaM Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition decoder:=Yh guestFn_decode_payload.
Definition gas_store:=Store(increment(strlit "pl")(n2w 88))YaBo.
Definition field_mark(p:prog 64):=match p with Seq(Store(Op Add[Var Local k;panLang.Const off])_)_=>bool_decide(k=strlit "pl" /\ off=n2w 88)|_=>false end.
Definition after_gas:=marked_tail field_mark decoder.
Example decoder_path:prefix_target field_mark[strlit "p"]decoder=Some(Seq gas_store after_gas).
Proof. reflexivity. Qed.
Fixpoint protects_field(key:mlstring) (slot:word 64) (p:prog 64):bool:=match p with|Seq(Store(Op Add[Var Local k;panLang.Const off])(Op _ _))q=>bool_decide(k=key/\ off<>slot) &&protects_field key slot q|panLang.Return(Var Local k)=>bool_decide(k=key) |_=>false end.
Lemma YckV {F} key slot p:protects_field key slot p=true ->forall(s t:state 64 F)ptr ret,Ya s key ptr ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord ptr/\memory t(ptr+slot)%w=memory s(ptr+slot)%w.
Proof.
induction p;intros Check entry end_ ptr ret Ptr E;cbn[protects_field]in Check;try discriminate Check.
- destruct p1;try discriminate Check;destruct e;try discriminate Check;destruct b;try discriminate Check;destruct l as[|x[|y[|z zs]]];try discriminate Check;destruct x;try discriminate Check;destruct v;try discriminate Check;destruct y;try discriminate Check;destruct e0;try discriminate Check.
apply Bool.andb_true_iff in Check as[Good Q];apply bool_decide_spec in Good as[->Sep].
destruct(YcY _ _ _ _ _ _ E)as(u&W&Tail).
pose proof(proj1(Ybl _ _ _ _ W))as Loc.
assert(P:Ya u key ptr)by(unfold Ya;rewrite Loc;exact Ptr).
destruct(IHp2 Q u end_ ptr ret P Tail)as(Ret&Mem);split;[exact Ret|rewrite Mem].
destruct(Yug _ _ _ _ W)as(value&V);destruct(Yx1 _ _ _ _ V)as(written& ->).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _ _ Ptr)V W)as(_&_&Frame).
apply Frame;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E.
destruct(_<=?_)in E;try discriminate E;injection E as Eq State;subst;auto.
Qed.
Example remaining_fields:protects_field(strlit "pl")(n2w 88)after_gas=true.
Proof. reflexivity. Qed.
End QaVz.
Module QaW0.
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
Import QN QT QU Qaa Qdx QaN Qbc Qam QJ QQ QaZ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qax QaM QZ Qaa Q3n Qg1 Qam QrT QaH.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaM QaN Qam Qgv.
Local Opaque guestAst evaluate_decls.
Import QaVz QaGT QaH QZ Q3n.
Definition YckW(q:prog 64):=forall F input(s t:state 64 F)raw pl ret,mapped s ->Ya s(strlit "p")raw ->Ya s(strlit "pl")pl ->w2n raw+420<=w2n pl ->w2n pl+136<dimword 64 ->YaBw s raw input(YUi input) ->evaluate(q,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Lemma YckX {F} input(s t:state 64 F)raw hi:memaddrs t=memaddrs s ->be t=be s ->w2n raw+420<=hi ->hi<dimword 64 -> (forall addr,w2n addr<hi ->memory t addr=memory s addr) ->YaBw s raw input(YUi input) ->YaBw t raw input(YUi input).
Proof.
intros D E Bound Fit Keep Bytes j J;unfold mem_load_byte;rewrite D,E,Keep;[apply Bytes;exact J|].
unfold byte_align;rewrite w2n_align,Yo by lia;change((w2n raw+j)/8*8<hi);lia.
Qed.
Lemma YckY off e q:off<136 ->YckW q ->YckW(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Off Tail F input s t raw pl ret M P Pl Bound Fit Bytes E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run).
destruct(Ybl _ _ _ _ Put)as(L&G).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&BE&_).
assert(K:forall addr,w2n addr<w2n pl ->memory u addr=memory s addr).
{ eapply(YsW s u _ _ _(w2n pl)M(Ybh s(strlit "pl")pl(n2w off)Pl));[rewrite Yo by lia;lia|exact Put]. }
exact(Tail F input u t raw pl ret(YI _ _ _ _ Put M)ltac:(unfold Ya;rewrite L;exact P)ltac:(unfold Ya;rewrite L;exact Pl)Bound Fit(YckX input s u raw(w2n pl)D BE Bound ltac:(lia)K Bytes)Run).
Qed.
Lemma YckZ:YckW(Seq gas_store after_gas).
Proof.
intros F input s t raw pl ret M P Pl Bound Fit Bytes E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Tail).
pose proof(YaBy s raw input P Bytes)as Value.
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 88)Pl)Value Put)as(_&Cell&_).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact Pl).
destruct(YckV _ _ _ remaining_fields _ _ _ _ Pu Tail)as(Out&Saved).
split;[exact Out|unfold Yj;rewrite Saved;exact Cell].
Qed.
Theorem Ycka:YckW YbyR.
Proof.
repeat first[exact YckZ|apply YckY;[lia|]].
Qed.
Theorem Yckb:YckW YbyS.
Proof.
apply(YckY 32);[lia|];apply(YckY 40);[lia|].
intros F input s t raw pl ret M P Pl Bound Fit Bytes E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval s ?e]=>e end in destruct(eval s e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YbyJ en z v(n2w 44) (proj1 M)eq_refl ltac:(discriminate)Body)as MG;destruct(evaluate_invariants _ _ _ _ Body)as(D&_&BE&_)end.
set(bound:=set_var(strlit "nwd")v(set_locals(locals s)z))in*.
assert(Mb:mapped bound)by exact(YI _ _ _ _ Body M).
assert(Bb:YaBw bound raw input(YUi input)).
{ apply(YckX input s bound raw(w2n pl)D BE Bound ltac:(lia));[intros a _;exact(f_equal(fun f=>f a)(f_equal fst MG))|exact Bytes]. }
exact(Ycka F input bound last raw pl ret Mb ltac:(apply Yat;[discriminate|exact P])ltac:(apply Yat;[discriminate|exact Pl])Bound Fit Bb Tail).
Qed.
End QaW0.
Module QaW1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qam Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdx QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QkN QaZ Qaa QU.
Import asm.
Import QaB Qw4 Qdx.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Qaa Qdx Q4L Q3t Q6z QaGQ QaGR Q3n QkN Qgv QaGS.
Definition Yckc keys(p:prog 64):=forall F(s t:state 64 F)pl scratch(cell:word 64),mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n cell<=w2n pl ->w2n pl+136<dimword 64 ->YbyK s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t cell=memory s cell.
Lemma Yckd keys off e:0<off<136 ->Yckc keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch cell M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
eapply(YsW s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybh _ _ _ _ Pl));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma Ycke keys off k:off<32 ->List.In k keys ->Yckc keys(panLang.Store(YbyM off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch cell M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbyM off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyM;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yabu _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Lemma Yckf keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->Yckc keys p.
Proof. intros H F s t pl scratch cell M _ _ _ _ _ E;pose proof(YdA _(Yb2 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs cell)Eq)]. Qed.
Lemma Yckg keys x y:(forall k,QaO.framed k x=true) ->Yckc keys x ->Yckc keys y ->Yckc keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch cell M P Sc Before Fit W E;destruct(Ya1 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch cell M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybf k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbyK u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch cell(YI _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma Yckh keys k sh op args body:k<>strlit "pl" ->Yckc(k::keys)body ->Yckc keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch cell M P Sc Below Fit W E;destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yx1 s op args v Ev)as(w& ->).
assert(Wb:YbyK(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch cell M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem Ycki:Yckc[]YbyO.
Proof.
repeat first[apply Yckg;[intro;reflexivity| |]|apply Yckh;[discriminate|]|apply Yckd;lia|apply(Ycke _ 0);[lia|cbn;auto]|apply(Ycke _ 8);[lia|cbn;auto]|apply(Ycke _ 16);[lia|cbn;auto]|apply(Ycke _ 24);[lia|cbn;auto]|apply Yckf;vm_compute;reflexivity].
Qed.
End QaW1.
Module QaW2.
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
Import QN QT QU Qaa QaN Qbc QJ QQ Qad Q5y QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qax Qac Qad Qae QZ Qaa QaGS Qg1 QrT.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QT2 Qad QaN Qcz Qgv Qac.
Local Opaque guestAst evaluate_decls.
Import QaGR QZ QaW0 QaGU QaW1 QaGS Q5y QaGQ Qcz Qfv Qac Qw4.
Example split_keeps_input_locals:prefix_target YbyN[strlit "pl";strlit "p"]YbyF=Some YbyU.
Proof. reflexivity. Qed.
Theorem Yckj {F} input(start s t:state 64 F)raw pl scratch hp ret:mapped start ->reached QG.entry_call start YbyF s ->Ya s(strlit "pl")pl ->Ya s(strlit "p")raw ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->Yn s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->YaBw s raw input(YUi input) ->evaluate(YbyF,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site Pl P Sc Below Gap H Room Fit Bytes E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yg9 _ _ _ _ split_keeps_input_locals _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(fun cell Inside=>Ycki F s pre pl scratch cell Ms Pl Sc Inside Small ltac:(intros k Bad;contradiction)Cut)as Frame.
pose proof(proj1(Frame pl ltac:(lia)))as G.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
assert(RawB:Ya b(strlit "p")raw)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact P).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxg,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(YbyD start entry z val hp M Mb Visit Hb ltac:(lia)Call)as Keep end.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mc:mapped bound)by exact(path_mapped _ _ _ _ M Rc).
assert(Bc:YaBw bound raw input(YUi input)).
{ intros j J;pose proof(Bytes j J)as Byte;unfold mem_load_byte in*.
set(addr:=byte_align(raw+n2w j)%w)in*.
assert(Bounds:w2n scratch+32<=w2n addr<=w2n pl)by(unfold addr,byte_align;rewrite w2n_align,Yo by lia;change(w2n scratch+32<=(w2n raw+j)/8*8<=w2n pl);lia).
assert(Dom:memaddrs bound=memaddrs s)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Ms))).
assert(BE:be bound=be s)by exact(eq_trans(reached_byte_order _ _ _ _ Rc)(eq_sym(reached_byte_order _ _ _ _ Site))).
change(memory bound)with(memory z);rewrite Dom,BE,(Keep addr ltac:(lia));change(memory(set_locals ls(dec_clock b)))with(memory b);rewrite<-Mem,(proj2(Frame addr Bounds));exact Byte. }
destruct(Yckb F input bound last2 raw pl ret Mc ltac:(apply Yat;[discriminate|exact RawB])ltac:(apply Yat;[discriminate|exact Pb])Gap Small Bc Body)as(Out&End).
destruct(Ysm _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;unfold bound in Body;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;unfold Yj;rewrite Dt;exact End].
Qed.
End QaW2.
Module QaW3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO QZ Qa3 Qax Qa6 Qad Qam Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QaH QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QfW Qbf Qa6m.
Import Q4L Q3t Q6z Q3n Qgv QaGU QaGR QaGQ QaW2 QaW0 Qg1 QZ QT2 QaVz.
Import GasLimit.
Theorem Yckk {F} input(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->w2n pl<=w2n Yy ->YaBw s raw input(YUi input) ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site P Hp Sc Below Gap Fit Bytes E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxW tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE YbxW tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(YdA _(YtP 3)YbxW eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YI _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn a h)in Ptr;unfold Yn in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yac pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaT.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaO.Ybf(strlit "p")YbxW eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcY _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybh b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YbyF u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Bu:YaBw u raw input(YUi input)).
{ apply(YckX input s u raw(w2n pl) (eq_trans(proj2 Mu)(eq_sym(proj2 Ms))) (eq_trans(reached_byte_order _ _ _ _ Su)(eq_sym(reached_byte_order _ _ _ _ Site)))Gap(w2n_lt pl));[|exact Bytes].
intros a0 Low;rewrite Other by(intro Eq;subst a0;lia).
change(memory z a0=memory s a0);rewrite Mem;exact(f_equal(fun m=>m a0)(f_equal fst Data:memory a=memory s)). }
destruct(Yckj input start u end_ raw pl scratch(Yac pl(n2w 136))ret M Su Pu Ru ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below Gap ltac:(unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim Bu End)as(Rv&W).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yex in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|exact W].
Qed.
End QaW3.
Module QaW4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QaH Qbc Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QQ Qae Qad QG.
Import lemmas.
Import QaLL QaLM QaGb QMc Qac Qa2 ProtectedGlobal.
Import GasLimit.
Import QaLN QaW3 QaGv Qg1 QZ.
Theorem Yckl {F} input(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YYi s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->YaBw s raw input(YUi input) ->extra.OPT_MMAP(eval s)Ybyl=Some[ValWord raw;ValWord n] ->evaluate(YYi,s)=(Some(panSem.Return ret),t) ->Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site Si H Sc Low Room Hi Cap RawLow RawHi Bytes A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcIy _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(YcIw pl)+32=w2n pl)by(apply YcIx;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Yckk input start entry z raw pl scratch val M Visit eq_refl H Sc RawLow RawHi Hi Bytes Call)as(_&Written).
destruct(YcIu start entry z pl(YcIw pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybh inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS inst u _(loc "pl")si pl Dest(YaT _ _ _)Put)as(_&W&Rest).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6)YcIp eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Ybyn u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
set(cell:=(pl+n2w 88)%w).
assert(Acell:w2n cell=w2n pl+88)by(unfold cell;apply Yo;pose proof(w2n_lt hp);lia).
assert(Frame:memory last cell=memory u cell).
{ apply(Ybzy F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last cell=panSem.Word(n2w(declaredGasLimit input)));rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End QaW4.
Module QaW5.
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
Import QN QT QU Qaa QaN Qdc Qbc QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv QaHE Qac Qad Qae QZ QaGc Qaa Qg4 Qg1 QrT.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qah Qkj QT2 Qad QaJD QaVy QaGb QaN QaGN Qcz QaGd Qgv QaHE Qac.
Local Opaque guestAst evaluate_decls.
Import QaW4.
Definition Yckm input(start:state 64 HostMemory)base scratch pl:=let raw:=(base+n2w 62)%w in exists en z n v,reached QG.entry_call start(Yh guestFn_decode_payload)en/\ evaluate(Yh guestFn_decode_payload,en)=(Some(panSem.Return v),z) /\Ya en(strlit "p")raw/\Ya en(strlit "len")n/\ Yn en pl/\FLOOKUP(globals en)(strlit "ssz_offs")=Some(ValWord scratch) /\ 540<=w2n n/\w2n raw+w2n n<=w2n pl/\w2n scratch+32<=w2n raw/\w2n pl<=w2n Yy/\YaC1 en raw input 62(w2n n).
Theorem Yckn input start final base scratch:mapped start ->Yc9L input start final base scratch ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yckm input start base scratch(Yac si(n2w 96)) /\ (YUi input=62 ->Yj final(Yac si(n2w 96))88=panSem.Word(n2w(declaredGasLimit input))).
Proof.
intros M(s&t&len&ret&Site&Run&Last&Np&Len&Si&Sc&Hp&Room&Away&Sep&Cap&Bytes)si.
set(np:=(base+n2w 18)%w)in*;set(pl:=Yac si(n2w 96))in*;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap|- *.
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site Run)as(v0&t0&V0&R0&E0&Mem0).
destruct(Yx1 _ _ _ _ V0)as(lo& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&Mem1);destruct(Yx1 _ _ _ _ V1)as(vh& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&Mem2);destruct(Yx1 _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yat;[discriminate|apply YaT]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yat;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(YckU start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaT)Q E2)as(c&Rc&Ec&Lc&Gc&A&B&D&Keep).
destruct(Yg9 _ _ _ _ Ybyv _ _ _ _ _ R2 E2)as(after&last&Path&_&_&_).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&_).
destruct(Ybyu b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaT)Q ltac:(lia)Room Cut)as(-> &Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in*.
assert(Args:extra.OPT_MMAP(eval c)Ybyl=Some[ValWord raw;ValWord n]).
{ cbn[Ybyl extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yat;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Rc Ec)as(vs&pc&ls&sh&val&z&end_&Inp&Look&Visit&Body&_&_).
rewrite Args in Inp;injection Inp as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M Rc)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Min:540<=w2n n)by(exact(YbxX en z val n(proj1(path_mapped _ _ _ _ M Visit))eq_refl Body)).
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite<-Plus;apply Yo;pose proof(w2n_lt si);lia).
assert(Window:YaC1 en raw input 62(w2n n)).
{ intros j J;rewrite<-Plus,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(44+j)ltac:(lia))as Original.
assert(Ad:w2n(np+n2w(44+j))%w=w2n np+(44+j))by(apply Yo;pose proof(w2n_lt si);lia).
assert(Above:w2n scratch+24<=w2n(byte_align(np+n2w(44+j))%w))by(unfold byte_align;rewrite w2n_align,Ad;change(w2n scratch+24<=(w2n np+(44+j))/8*8);lia).
assert(Dm:memaddrs en=memaddrs s)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M Visit))(eq_sym(proj2(path_mapped _ _ _ _ M Site))))).
assert(Endian:be en=be s)by(exact(eq_trans(reached_byte_order _ _ _ _ Visit)(eq_sym(reached_byte_order _ _ _ _ Site)))).
unfold mem_load_byte;rewrite Dm,Endian;change(memory en)with(memory c);rewrite Keep by exact Above.
replace(62+j)with(18+(44+j))by lia;exact Original. }
split.
2:{ intro Offset;assert(Field:YaBw c raw input(YUi input))by(rewrite Offset;intros j J;exact(Window j ltac:(lia))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yat;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yn c pl)by(unfold Yn;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(W:Yj t2 pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ apply(Yckl input start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(lia)ltac:(lia)Field Args Ec). }
unfold Yj;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);exact W. }
exists en,z,n,val;split;[exact Visit|];split;[exact Body|];split;[reflexivity|];split;[reflexivity|].
split;[change(Yn c pl);unfold Yn;rewrite Gc;exact Hp|].
split;[change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite Gc;exact Sc|].
rewrite Plus in Sl;fold n in Sl;split;[exact Min|];split;[apply(N.le_trans _ _ _ Sl);lia|];split;[change(w2n scratch+32<=w2n raw);lia|];auto.
Qed.
Theorem Ycko input ctxt s0 k s t base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->Yn s base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yj t(Yac si(n2w 96))88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros D At Run Hp;destruct(Yc1A input ctxt s0 k s t D At Run)as(b&scratch&Hb&Bytes).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yc9M input(set_clock k s0)t base scratch M Bytes)as(Start&View).
exact(proj2(Yckn input(set_clock k s0)t base scratch M View)Start).
Qed.
End QaW5.
Module QaW6.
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
Import QN QT QU QaN Qbc QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaj QaN Qgv Qax Q3n Qg1 QrT.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaN Qgv.
Local Opaque guestAst evaluate_decls.
Import Qn1 QcY Qaj Q3n.
Definition Yckp:=Yh guestFn_check_gas_limit.
Definition Yckq:=match Yckp with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma Yckr {F} g tail(s t:state 64 F)v:v<>ValWord(n2w 0) ->evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros NZ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:Test;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;exfalso;apply NZ;congruence.
Qed.
Theorem Ycks {F}(s t:state 64 F)lim v:Ya s(strlit "gas_limit")lim ->v<>ValWord(n2w 0) ->evaluate(Yckp,s)=(Some(panSem.Return v),t) ->5000<=w2n lim.
Proof.
intros Lim NZ E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&delta&mid&last&A&L&Call&Tail&_).
lazymatch type of Tail with evaluate(_,?en)=_=>assert(Le:Ya en(strlit "gas_limit")lim)by(apply Yat;[discriminate|exact Lim])end.
destruct(Yckr _ _ _ _ _ NZ Tail)as(_&T1);destruct(Yckr _ _ _ _ _ NZ T1)as(_&T2).
destruct(Yckr _ _ _ _ _ NZ T2)as(Test&_);destruct(YP7 _ _ _ Test)as(x&min&X&Y&Bound).
lazymatch type of Le with Ya ?en _ _=>change(Ya en(strlit "gas_limit")x)in X end;unfold Ya in Le,X;rewrite Le in X;injection X as<-;injection Y as<-;exact Bound.
Qed.
Definition Yckt:=match Yh guestFn_udiv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma Ycku {F}(s t:state 64 F)ret a b:code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->b<>n2w 0 ->evaluate(Yh guestFn_udiv,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C A B NZ E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,B in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,udivmod_declaration in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbyG en z _ b C eq_refl NZ Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Ygj no_reads YhD Yckt eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.
Theorem Yckv {F}(s t:state 64 F)parent ret:code s=Yi ->Ya s(strlit "parent_gas_limit")parent ->evaluate(Yckp,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C P E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Ycku en z v parent(n2w 1024)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Ygj no_reads YhD Yckq eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.
End QaW6.
Module QaW7.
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
Import QN QT QU QaN Qdc Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh QKd Qav Qw4 Qbo QZ Qc8 QUo QaNR QrT QaNS QaW6.
Definition gas_limit_args:= [Ykf(strlit "pl")88;Ykf(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:code s=Yi ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->reached payload_gas_suffix s p u ->transaction_array_mark p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\5000<=w2n limit/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(Ykf(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(Ykf(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yhi _ _ _ A)as(lim& ->);destruct(Yhi _ _ _ B)as(parent& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as<-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Yckp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Yckp,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Yckv en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(Yckp,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);pose proof(Ycks en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YcQo _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(Yckp,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaW7.
Module QaW8.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh QKd Qav Qw4 Qbo QaHI QaHK QyW QrT QaNS.
Definition layout_view {F} (s:state 64 F)l g:= (FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yi ->reached b s p u ->transaction_array_mark p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya4 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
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
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(YcQs _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,QaHJ.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QaW8.
Module QaW9.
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
Import QN QT QaN QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh Qav Qw4 Qbo QaHI QaHK QyW QrT QaNS QaVK Qbg QaW8.
Definition Yckw {F}(a b:prog 64)(s:state 64 F)p u:Yd7(Seq a b)=false ->code s=Yi ->excludes_site Yd7 outside_array_callers a=true ->reached(Seq a b)s p u ->Yd7 p=true ->exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaS _ _ setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition Yckx(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yi ->reached b s p u ->Yd7 p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma Ycky k sh e b:(k=strlit "nh" \/k=strlit "parent") ->Yckx b ->Yckx(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya4 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yckz a b:Yd7(Seq a b)=false ->excludes_site Yd7 outside_array_callers a=true -> (forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->Yckx b ->Yckx(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(Yckw _ _ _ _ _ Off C X R Mark)as(z&E&Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v&V&H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma Ycl0 k e b:(k=strlit "block_hashes" \/k=strlit "block_hashes_n") ->Yckx b ->Yckx(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply Yckz;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ycl1 a b:Yd7(Seq a b)=false ->excludes_site Yd7 outside_array_callers a=true ->is_raise_guard a=true ->Yckx b ->Yckx(Seq a b).
Proof.
intros Off X G P;apply Yckz;[exact Off|exact X| |exact P];intros F s t E;destruct(YcQs _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem Ycl2:Yckx headers_after.
Proof.
unfold headers_after,QaHJ.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply Ycky;[auto|];apply Ycl1;[reflexivity|reflexivity|reflexivity|];apply Ycky;[auto|].
apply Ycl0;[auto|];apply Ycl0;[auto|];apply Ycl1;[reflexivity|reflexivity|reflexivity|];apply Ycl1;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QaW9.
Module QaWA.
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
Import QN QT QU QaN Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav Qw4 Qbo Qc8 QUo QaNR QrT QaNS QaW6 Qbg QaVK QaW7 QaW9.
Theorem Ycl3 {F}(s u:state 64 F)p pl:code s=Yi ->Ya s(strlit "pl")pl ->reached payload_gas_suffix s p u ->Yd7 p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(Ykf(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(Ykf(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yhi _ _ _ A)as(lim& ->);destruct(Yhi _ _ _ B)as(parent& ->).
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Yckp,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Yckp,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Yckv en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(Yckw gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(YcQo _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(Yckp,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QaWA.
Module QaWB.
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
Import QN QT QU QaN QJ QQ QaX Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4.
Local Opaque guestAst evaluate_decls.
Import Qas QaHK QaW7 QaW9 QaWA QaNK Qbg.
Theorem Ycl4 {F}(h u:state 64 F)p si pl high st pad out:mapped h ->Yse h high st pad out ->Ya h(strlit "si")si ->Ya h(strlit "pl")pl ->reached QaHK.headers_after h p u ->Yd7 p=true ->exists b,reached db_bindings b p u/\mapped b/\Yse b high st pad out/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\memory b=memory h.
Proof.
intros M(Arena&Floor&St&Pad&Out)Si Pl Rest Mark.
destruct(Ycl2 _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(Ymf _ _ _ _ R),(Ymf _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
destruct(Ycl3 v u p pl Cv Pv R Mark)as(b&Rb&Mb&Gb&Pb&Db&Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(Ymf _ _ _ _ Rb),(Ymf _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaH;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
End QaWB.
Module QaWC.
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
Import Parameters SourceSemantics.
Import QQ QaZ Qaa QZ QJ QaND.
Import alignment.
Import QaNK QaNL Qbo Qav Qbg QaVK QgX.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:code s=Yi ->Yd7 p=true ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(pc&b&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem Ycl5 {F}(s u:state 64 F)si n m high st pad out p:mapped s ->Yse s high st pad out ->Ya s(strlit "si")si ->Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQH(strlit "nodedb"))s p u ->Yd7 p=true ->exists z,reached YcQV z p u/\mapped z/\Yse z high st pad out/\ (forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\ (forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc&ls&rt&ret&t&Site&Run&Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQU s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yo by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q&ls2&rt2&rv&last&Call&End&Tail).
destruct(YcQU b last si 56 m(w2n si)high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)as(Mz&Wz&Kept&Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QaWC.
Module QaWD.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QQ QJ.
Import alignment.
Import Qas QaS Qav QgX QnX Qaz QaY QaW9 Qgu Qbg QF3 QgU Qa8.
Theorem Ycl6 {F}(s u:state 64 F)high p:mapped s ->Y7 s ->YaK high(globals s) ->reached YcQV s p u ->Yd7 p=true ->exists z,reached YcR0 z p u/\mapped z/\locals z=locals s/\Y7 z/\YaK high(globals z) /\ forall a,sourceBase<=w2n a ->w2n a+8<=high ->memory z a=memory s a.
Proof.
intros M A Floor Path Mark;rewrite state_setup_shape in Path.
destruct(Yckw(discard "state_init" YFD)YcR0 s p u eq_refl(proj1 M)eq_refl Path Mark)as(z&Init&Rest).
exists z;split;[exact Rest|];split;[exact(YI _ _ _ _ Init M)|].
destruct(YbM _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
split;[reflexivity|].
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
destruct(YcQz(set_locals ls(dec_clock s))mid high val M A Floor Call)as(Az&Fz).
split;[exact Az|];split;[exact Fz|];intros a Lo Hi.
destruct Floor as(hp&Hp&Bound&Cap).
assert(F0:YaK(w2n a+8)(globals s))by(exists hp;split;[exact Hp|lia]).
exact(YcQn(set_locals ls(dec_clock s))mid a val M A Lo F0 Call).
Qed.
Example setup_tail_spine:forallb(YaG Yd7 Ydu)(functions guestAst)=true/\ checked_spine Yd7 Ydu YcR0=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ycl7 {F}(s t:state 64 F):code s=Yi ->reached YcR0 s YeB t ->s=t.
Proof.
intros C R;exact(YccJ Yd7 Ydu(proj1 setup_tail_spine)YcR0 s s t YeB(proj2 setup_tail_spine)C eq_refl(reached_root _ _)R).
Qed.
End QaWD.
Module QaWE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaVl QaVT QaEa Qa09 QeH Qaj QaNG QaNE Qnm QjW Qa1 Qax QU QN QT QQ QaO Qa2 QaS QdM Qbc QaEU QxW QdG Qad Qae.
Import QaVk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma Ycl8 {F}(s t:state 64 F)tab keys nodes order cap count arr st pad out lo hi ret:mapped s ->YKO s tab keys nodes order cap 0 ->YaK(w2n order+(cap+1)*8)(globals s) ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->Ya s(strlit "n")count ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<w2n count ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->YGk s arr(w2n count)lo hi ->evaluate(YcQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\Yqw t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &SeqRun& ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as Result _;subst r;exact(False_rect _(YfQ row_loop eq_refl _ _ _ Loop)). }
assert(Tb:Ya b(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
pose proof(YckB b u tab keys nodes order cap count arr st pad out lo hi M(conj Index(or_introl eq_refl))Heap Low An Ao(YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])Tb ltac:(apply Yat;[discriminate|exact Arr])St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Loop)as Registered.
pose proof(Ybf(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as Value Final;subst ret z.
exact(conj eq_refl Registered).
Qed.
Local Example witness_table_constructor:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ycl9 {F}(s t:state 64 F)tab cap count arr st pad out lo hi ret:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "cap")(n2w cap) ->Ya s(strlit "n")count ->Ya s(strlit "slice_arr")arr ->2*w2n count+2<=cap<=4294967296 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<w2n count ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*w2n count<=w2n tab ->YGk s arr(w2n count)lo hi ->evaluate(Ya6E,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\Yqw t tab arr(w2n count)lo hi.
Proof.
intros M Hp Range Al Cp N Arr Bounds St Pad Out As Ap SeparatedRanges KeyFit Fits Rows Run.
rewrite YcQJ in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&shape&val&mid&z&Args&Lookup&Call&Fill& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M),witness_table_constructor in Lookup.
destruct(_&&_)%bool;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st0)=_=>set(entry:=st0)in*end.
destruct(YcQN entry mid tab(w2n count)cap val M Hp Range Al eq_refl eq_refl Bounds Call)as(-> & (keys&nodes&order&Index) &Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Ybcd entry mid tab(n2w 32)(n2w cap)(ValWord tab) (proj1 M)Hp(proj2 Range)eq_refl eq_refl ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)as(ks&ns&os&frontier&Ks&Ns&Os&_&An&Ao&Front&_&Space).
rewrite Cap in Space.
assert(Layout:YdT mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_&_&L)|(pos&next&_&B&_)];[exact(proj1 L)|lia]. }
destruct Layout as(_&Low&_&_&_&_&_& [_ K] & [_ N0] &_& [_ O0]).
rewrite K in Ks;injection Ks as<-;rewrite N0 in Ns;injection Ns as<-;rewrite O0 in Os;injection Os as<-.
destruct(Ybe9 entry mid tab(ValWord tab)M Hp(proj2 Range)Call)as(stop&Pstop&_&Limit).
unfold Yn in Front;rewrite Front in Pstop;injection Pstop as<-.
assert(Heap:YaK(w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in*.
assert(Tb:Ya b(strlit "t")tab)by apply YaT.
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_htab_new)=true ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Kc;exact(YbP k _(YbL k 6)_ Kc entry mid _(proj1 M)Call). }
assert(RowsB:YGk b arr(w2n count)lo hi).
{ apply(YckA s b arr tab(w2n count)lo hi Fits Rows);intros a _ Before;exact(Old a Before). }
destruct(Ycl8 b z tab keys nodes order cap count arr st pad out lo hi ret(YI _ _ _ _ Call M)Index Heap ltac:(lia)An Ao ltac:(apply Yat;[discriminate|exact N])Tb ltac:(apply Yat;[discriminate|exact Arr])ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)As Ap SeparatedRanges KeyFit Fits(proj1 Bounds)ltac:(change(cap<18446744073709551616);lia)RowsB Fill)as(Value&Final).
exact(conj Value Final).
Qed.
Theorem YclA {F}(s t:state 64 F)tab count arr st pad out lo hi ret:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w count) ->count<1073741824 ->Ya s(strlit "slice_arr")arr ->w2n arr+16*count<=w2n tab ->YGk s arr count lo hi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<count ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\Yqw t tab arr count lo hi.
Proof.
intros M Hp Range Al N Small Arr Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4))(Seq YRg Ya6E),s)= (Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YRg,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as Val _;subst r;exact(False_rect _(YfQ YRg eq_refl _ _ _ Loop)). }
destruct(YcQM b mid count ltac:(apply Yat;[discriminate|exact N])(YaT _ _ _)Small Loop)as(cap&Cp&Bounds&Count).
pose proof(Ygj(fun _=>false)(fun _ H=>False_rect _ ltac:(discriminate H))YRg eq_refl b mid None(proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals mid=globals s)in Gl.
assert(Width:w2n(n2w count:word 64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(count<18446744073709551616);lia]).
assert(Descs:YGk mid arr count lo hi)by(unfold YGk,descriptor in*;rewrite Mem;exact Rows).
assert(ArrB:Ya b(strlit "slice_arr")arr)by(apply Yat;[discriminate|exact Arr]).
assert(ArrM:Ya mid(strlit "slice_arr")arr)by(unfold Ya;rewrite(Ybf(strlit "slice_arr")YRg eq_refl b mid None Loop Logic.I);exact ArrB).
destruct(Ycl9 mid z tab cap(n2w count)arr st pad out lo hi ret(YI _ _ _ _ Loop M)ltac:(unfold Yn;rewrite Gl;exact Hp)Range Al Cp Count ArrM ltac:(rewrite Width;exact Bounds)ltac:(rewrite Gl;exact St)ltac:(rewrite Gl;exact Pad)ltac:(rewrite Gl;exact Out)As Ap ltac:(rewrite Width;exact SeparatedRanges)KeyFit ltac:(rewrite Width;exact Fits)ltac:(rewrite Width;exact Descs)Body)as(V&Owned).
rewrite Width in Owned;exact(conj V Owned).
Qed.
End QaWE.
Module QaWF.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaND QaWE QaVT Qae Qad QQ QJ QN QT QU QaZ QZ Qc8 Qa0B QUo.
Import QaVk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YclB {F}(s t:state 64 F) (si arr tab st pad out:word 64)off n lo hi p ls rt ret:mapped s ->Ya s(strlit "si")si ->Yj s si off=panSem.Word arr ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->w2n arr+16*n<=w2n tab ->YGk s arr n lo hi ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<n ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord tab/\Yqw t tab arr n lo hi.
Proof.
intros M Si Ptr Count Small Fits Rows Hp Range Align St Pad Out As Ap SeparatedRanges KeyFit(args&Args&Look&_)Run.
cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")off))as[x|]eqn:X in Args;[|discriminate Args].
destruct(Yhi _ _ _ X)as(base& ->).
destruct(eval s(Ykf(strlit "si")(off+8)))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(Yhi _ _ _ Y)as(count& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w off)Si)X)as A.
pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w(off+8))Si)Y)as B.
change(Yj s si off=panSem.Word base)in A.
change(Yj s si(off+8)=panSem.Word count)in B.
rewrite Ptr in A;injection A as<-.
rewrite Count in B;injection B as<-.
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in*end.
exact(YclA entry t tab n arr st pad out lo hi ret M Hp Range Align eq_refl Small eq_refl Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run).
Qed.
End QaWF.
Module QaWG.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaVk QaVl QaNJ QaNK QaND Qa0B Qae Qad QQ QJ QN QT QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YclC {F}(s t:state 64 F) (si tab descriptors codebase st pad out:word 64)n m lo hi p ls rt ret:mapped s ->Ya s(strlit "si")si ->Yn s codebase ->sourceBase<=w2n codebase<=w2n Yy ->w2n codebase mod 8=0 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab -> (0<n ->w2n st+200<=w2n descriptors/\w2n pad+136<=w2n descriptors/\w2n out+32<=w2n descriptors) ->w2n descriptors+16*n<=w2n codebase ->Yqw s tab descriptors n lo hi ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args 56)p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->Yqw t tab descriptors n lo hi.
Proof.
intros M Si Hp Fit Align Count Small St Pad Out As Ap GapSt GapPad GapOut Separated Array Owner Entry Run.
assert(Keep:forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n codebase ->memory t a=memory s a).
{ intros a A B C D.
exact(proj1(proj2(YcQQ s t si 56 m codebase st pad out a p ls rt ret M Si Count Small Hp Fit Align St Pad Out As Ap A B C D Entry Run))). }
pose proof Entry as(args&Args&Look&Fuel).
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YcQS(set_locals ls(dec_clock s))t(w2n codebase)ret M ltac:(exists codebase;split;[exact Hp|lia])Run)as Floor.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Endian&_).
apply(Yck9 s t tab descriptors n lo hi codebase Owner Hp Floor Dom Endian).
- intros a Above Below;apply Keep;lia.
- destruct(Yck6 s tab descriptors n lo hi Owner)as(_&Rows).
destruct(N.eq_dec n 0)as[->|Positive];[intros i Below;lia|].
destruct(Separated ltac:(lia))as(A&B&C).
apply(YckA s t descriptors codebase n lo hi Array Rows).
intros a Above Below;apply Keep;lia.
Qed.
End QaWG.
Module Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN Qax Qab.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yfc {F} root(start s t:state 64 F)key sh f args q ret:reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ reached root start q(set_var key v(set_locals(locals s)mid)) /\ evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last/\clock t=clock last.
Proof.
intros At Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&mid&last&A&L&Get&End&Exit).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&Visit&Get1&Post&End1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;split;reflexivity]]]]]].
Qed.
End Qfn.
Module QbM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qc5 Qab Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qh8 Qd0 Qhl QdG.
Import lemmas.
Import panLang.
Import Qf9.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QeM Qg9 Qan QaNo QMd QaNp Qmc Q9r QaNr QaNs.
Import alignment.
Import Qf9 QdG Qa7 Qi9 Qau Qmc QaT Qc5.
Definition Yng tab a:=Build_table_instance tab 20 3 a.
Lemma Ydn {F}(s:state 64 F)hp r b n:YaC s hp r ->YV r b n ->w2n(Yq r)<=w2n b/\w2n b+n<=w2n hp.
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&Shape)Seg.
assert(L:exists p,YdT s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))p(Yav r)(table_stride r)(Yc9(table_arrays_at r))).
{ destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(p& (Head&NodeEnd&OrdEnd) &Key&KeyEnd&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YclD {F}(s:state 64 F)hp stop r:YaC s hp r ->w2n hp<=w2n stop ->YaC s stop r.
Proof. intros(Base&Width&Wide&Min&Ak&An&Ao&End&R)Grow;split;[exact Base|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact R]]]]]]]]. Qed.
Lemma YclE {F}(s:state 64 F)hp tab owns:YAD s hp tab 20 24 owns ->sourceBase<=w2n tab ->exists a,YaC s hp(Yng tab a) /\Yau owns(Yng tab a).
Proof.
intros(ks&ns&ord&h&Layout&Head&Empty&Min&Ak&An&Ao&End&Sep)Base.
exists(Build_table_arrays ks ns ord h);split;[|apply(proj2(YfH _ _));exact Sep].
split;[exact Base|split;[unfold Ylf;auto|split;[change(8<=24);lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;auto]]]]].
Qed.
Lemma YclF {F}(s:state 64 F)hp bs tab owns:YyY s hp bs tab owns ->exists a,YaC s hp(Yng tab a) /\Yau owns(Yng tab a).
Proof.
intros(_&_&Low&Gap&_&_&Shape).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia).
destruct Shape as[E|L];[exact(YclE _ _ _ _ E Base)|].
destruct(YcTk _ _ _ _ _ _ L)as(a&Contents&Sep);exists a;split;[|apply(proj2(YfH _ _));exact Sep].
split;[exact Base|split;[unfold Ylf;auto|split;[change(8<=24);lia|exact Contents]]].
Qed.
Lemma YclG {F}(s:state 64 F)hp tab a owns:YaC s hp(Yng tab a) ->Yau owns(Yng tab a) ->YAD s hp tab 20 24 owns \/YHX s hp tab 20 24(Ywa owns tab 24).
Proof.
intros(_&_&_&Min&Ak&An&Ao&End&Shape)Apart;pose proof(proj1(YfH _ _)Apart)as Sep.
destruct Shape as[(L&Head&Root)|(p&q&R&Range&Twice)];[left|right].
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj L(conj Head(conj Root(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj R(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))).
Qed.
End QbM.
Module QaWH.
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
Import QN QT QQ QaP Qad QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Qc5 Qp2 Qr1 QyK Qyw Qmp Qca QaT QeE QxC Qde QGe Qbk QGq QGr QGx QaN Qas QaNi Qbx Qdp QaNj Qe2.
Lemma YclH {F}(s:state 64 F)base hi endp lastlo rows row:records_in_order s base lastlo endp[row] ->forall lo,records_in_order s base lo hi(rows++[row]) ->w2n lo<=w2n endp/\records_in_order s base lo endp(rows++[row]).
Proof.
intros Last;induction rows as[|r rs IH];intros lo All.
- destruct Last as(t&stop&L&Rec&U&Tail).
destruct All as(t' &stop' &L' &Rec' &_).
destruct Rec as((D&Slot) &Size&Empty);destruct Rec' as((_&Slot') &_).
rewrite Slot in Slot';injection Slot' as<-.
split;[lia|];exists t,stop;split;[exact L'|split;[exact(conj(conj D Slot)(conj Size Empty))|auto]].
- destruct All as(t&stop&Low&Rec&Bound&More).
destruct(IH stop More)as(Fit&Kept);pose proof(proj1(proj2 Rec))as Span.
split;[lia|];exists t,stop;exact(conj Low(conj Rec(conj Fit Kept))).
Qed.
Theorem YclI {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists base key,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord key) /\ sourceBase<=w2n base/\w2n base+80<=w2n(Yac base(n2w 80)) /\ records_in_order t base(Yac base(n2w 80))key(block_rows++[YaJ]).
Proof.
intros M A Run;destruct(YcRz s t ret M A Run)as(base&stop&B&Low&H&Align&Room&Tables).
destruct(YcT7 s t ret M A Run)as(owner&lo&key&Bind&K&Bound&Last).
rewrite B in Bind;injection Bind as<-.
destruct(YclH t base stop key lo block_rows YaJ Last _ Tables)as(High&Ready).
exists base,key;split;[exact B|split;[exact K|split;[exact Low|split;[|exact Ready]]]].
assert(Available:w2n(n2w 80:word 64)<=w2n(Yy-base)%w).
{ rewrite word_sub_w2n by(apply WORD_LS;lia);change(80<=w2n Yy-w2n base);lia. }
exact(YaAJ base(n2w 80)ltac:(lia)Available).
Qed.
End QaWH.
Module Qgd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal Qbx.
Open Scope N_scope.
Import Parameters.
Import Qa8 QgV QbN QbG Qgu Qaz Qak QQ Qdk QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QcS Qbk Qca QeE QaT QG Qc5.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qay.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=YAD s hp tab 20 24 YA5/\w2n tab+88<=w2n(YD bs) /\ YAD s(YD bs)tab 20 24 YA5.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s -> (forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E&Bound&Tight)Grow Dom Cells;split;[exact(YPh _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YPh _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Import Qde QaWH QaV3 Qay.
Definition Ysy {F}(s:state 64 F) (bs:word 64):=w2n bs+80<=w2n(Yac bs(n2w 80)) /\w2n bs+80<=w2n(YD bs) /\ records_in_order s bs(Yac bs(n2w 80)) (YD bs) (block_rows++[YaJ]).
Lemma YclJ {F}(s t:state 64 F)bs:Ysy s bs ->memaddrs t=memaddrs s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n(YD bs) ->memory t a=memory s a) ->Ysy t bs.
Proof.
intros(Low&Top&Rows)Dom Keep;split;[exact Low|split;[exact Top|]].
apply(Ych8 s t _ _ _ _ Dom);[lia| |exact Keep|exact Rows].
intros r InR;assert(B:record_offset r+8<=80).
{ apply in_app_or in InR as[Old|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ Old)|reflexivity]. } lia.
Qed.
Theorem YclK input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->exists bs hp,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\Yn st hp/\ w2n(YD bs)+64<=w2n hp/\Ysy st bs.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeB<>Call(Some(None,None))(strlit "state_init")YFD)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykw _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
pose proof(YbL0 input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(YclI _ _ _ Mi Ar Run)as(bs&key&G&K&Low&Start&Rows).
destruct(YcTG _ _ _ Mi Ar Run)as(bs' &B2&Addr);rewrite G in B2;injection B2 as<-;rewrite K in Addr;injection Addr as ->.
destruct(YcPx start _ _ _ M(Yab _ _ _ D)E Run)as(w&Kw&stop&Ptr&Floor&Fits).
change(FLOOKUP(globals last)sk_key=Some(ValWord w))in Kw;rewrite K in Kw;injection Kw as<-.
pose proof Rows as(tab&endp&Below&Rec&End&_);pose proof(proj1(proj2 Rec)).
exists bs,stop;split;[exact G|split;[exact Ptr|split;[lia|split;[exact Start|split;[lia|exact Rows]]]]].
Qed.
End Qgd.
Module Qbh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qca QaT Qc5 Qab QaK Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qd0 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QeM QaNo QMd QaNp Qmc Q9r QaNr QaNs.
Import alignment.
Import QaK Qa7 Qi9 Qau Qmc QaT Qc5 QbM QeE Qbk.
Definition YPK r:=Ylf(record_key_size r) /\8<=record_stride r/\record_stride r=8*(record_stride r/8).
Lemma YclL r:List.In r(block_rows++[YaJ]) ->YPK r.
Proof. cbn[block_rows YaJ app List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YPK,Ylf;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Lemma YclM {F}(s:state 64 F)tab stop row:sourceBase<=w2n tab ->YPK row ->YAD s stop tab(record_key_size row)(record_stride row)YA5 ->exists item,Yq item=tab/\Yav item=record_key_size row/\table_stride item=record_stride row/\YaC s stop item.
Proof.
intros Base(Width&Wide&Eq)(ks&ns&ord&half&Layout&Head&Empty&Min&Ak&An&Ao&End&_).
set(r:=Build_table_instance tab(record_key_size row)(record_stride row/8)(Build_table_arrays ks ns ord half)).
assert(Str:table_stride r=record_stride row)by exact(eq_sym Eq).
exists r;split;[reflexivity|split;[reflexivity|split;[exact Str|]]].
unfold YaC;rewrite Str;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(conj Min(conj Ak(conj An(conj Ao(conj End(or_introl(conj Layout(conj Head Empty)))))))).
Qed.
Fixpoint ordered_instances {F}(s:state 64 F)(lo hi:word 64)(items:list table_instance):Prop:=match items with[]=>w2n lo<=w2n hi|r::rs=>exists stop,w2n lo<=w2n(Yq r) /\ w2n(Yq r)+88<=w2n stop/\YaC s stop r/\ordered_instances s stop hi rs end.
Definition YaU {F}(s:state 64 F)bs row item:=Yao s bs(record_offset row)(Yq item) /\Yav item=record_key_size row/\table_stride item=record_stride row.
Lemma YclN {F}(s:state 64 F)bs hi rows:forall lo,sourceBase<=w2n lo -> (forall row,List.In row rows ->YPK row) ->records_in_order s bs lo hi rows ->exists items,List.Forall2(YaU s bs)rows items/\ordered_instances s lo hi items.
Proof.
induction rows as[|r rs IH];intros lo Base Check Records;[exists[];split;[constructor|exact Records]|].
destruct Records as(tab&stop&Low& (Slot&Span&Empty) &Top&More).
destruct(YclM s tab stop r ltac:(lia) (Check r(or_introl eq_refl))Empty)as(item&Addr&Size&Str&Ready).
destruct(IH stop ltac:(lia)ltac:(intros q Q;apply Check;now right)More)as(items&Reps&Ordered).
exists(item::items);split;[constructor;[unfold YaU;rewrite Addr;auto|exact Reps]|].
exists stop;rewrite Addr;auto.
Qed.
Lemma YclO {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->w2n lo<=w2n hi.
Proof. induction items as[|r rs IH];intros lo H;[exact H|destruct H as(stop&L&Span&_&Tail);specialize(IH stop Tail);lia]. Qed.
Lemma YclP {F}(s:state 64 F)hi items:forall lo r,ordered_instances s lo hi items ->List.In r items ->exists stop,w2n lo<=w2n(Yq r) /\w2n stop<=w2n hi/\YaC s stop r.
Proof.
induction items as[|p ps IH];intros lo r H Member;[contradiction|];destruct H as(hp&L&Span&Ready&Tail).
destruct Member as[<-|M];[exists hp;exact(conj L(conj(YclO _ _ _ _ Tail)Ready))|].
destruct(IH hp r Tail M)as(stop&Low&Top&Layout);exists stop;split;[lia|auto].
Qed.
Lemma YclQ {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->forall r q,List.In r items ->List.In q items ->Yq r<>Yq q ->Yau(YV q)r.
Proof.
induction items as[|p ps IH];intros lo H r q R Q Ne;[contradiction|].
destruct H as(hp&Low&Bound&Ready&Tail);destruct R as[<-|R],Q as[<-|Q];[contradiction| | |exact(IH hp Tail r q R Q Ne)].
- destruct(YclP _ _ _ _ q Tail Q)as(stop&Bot&Top&I).
intros b n c k X Y;destruct(Ydn _ _ _ b n I X);destruct(Ydn _ _ _ c k Ready Y);right;lia.
- destruct(YclP _ _ _ _ r Tail R)as(stop&Bot&Top&I).
intros b n c k X Y;destruct(Ydn _ _ _ b n Ready X);destruct(Ydn _ _ _ c k I Y);left;lia.
Qed.
Theorem YclR {F}(s:state 64 F)lo hi hp items(owns:word 64->N->Prop):ordered_instances s lo hi items ->w2n hi<=w2n hp -> (forall b n,owns b n ->w2n b+n<=w2n lo \/w2n hi<=w2n b) ->Yd1 s hp owns items.
Proof.
intros H End Apart;split;[|exact(YclQ _ _ _ _ H)].
intros r InR;destruct(YclP _ _ _ _ r H InR)as(stop&Low&Top&Ready).
split;[apply(YclD s stop hp r Ready);lia|intros b n c k Owned Seg;destruct(Ydn _ _ _ _ _ Ready Seg);destruct(Apart b n Owned);unfold YU;intuition lia].
Qed.
End Qbh.
Module Qcx.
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
Import QaNM Qe2 Qfw QaT Qca Qfn Qbh Qau QaK Qaa QN QT QU QQ QJ Qab Qag Qad Qae Qbc QaD Qa7 Qar QnF QZ QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YclS:=Build_record_table 32 32 32 32.
Definition YclT:=YbnP(strlit "ws")YclS.
Definition YclU:=DecCall(strlit "t")One(strlit "htab_new")(YHL 32 32) (Seq YclT YP2).
Example witness_cache_initializer_shape:YcQa=Seq(Store(YRp(strlit "ws")(n2w 24))(Var Local(strlit "root")))YclU.
Proof. reflexivity. Qed.
Theorem YclV {F}(s t:state 64 F)ws tab ret:mapped s ->Yn s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(YclU,s)=(Some(panSem.Return ret),t) ->exists z hp item,reached YclU s YP2 z/\ (exists last,evaluate(YP2,z)=(Some(panSem.Return ret),last) /\Yl t=Yl last) /\ Yn z hp/\aligned 3 hp/\w2n tab+88<=w2n hp<=w2n Yy/\ FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) /\Yao z ws 32 tab/\ Yq item=tab/\Yav item=32/\YaC z hp item.
Proof.
intros M H A Low Max Ws Before Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&rv&mid&last&Args&Lookup&Enter&Get&Post&Tail&End&_).
cbn[YHL extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?call_entry)=_=>set(callee:=call_entry)in Get end.
destruct(Y4l callee mid tab 32 32 32 rv M H Low Max A eq_refl eq_refl eq_refl Get)as(-> &hp&Table).
set(entry:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in*.
assert(W:Ya entry(strlit "t")tab)by apply YaT.
assert(Keep:forallb(Qag.entry_ok(strlit "ws")YTR)(functions guestAst)=true/\ keeps_key(strlit "ws")YTR(Yh guestFn_htab_new)=true)by(vm_compute;split;reflexivity).
assert(EntryWs:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
rewrite(Yap _ _(proj1 Keep) (Yh guestFn_htab_new,callee) (proj1 M)(proj2 Keep)_ _ Get);exact Ws. }
destruct(YaE YclT YP2 entry last ret eq_refl Tail)as(z&Store&RunBlock).
change(Yys entry tab hp 32 32)in Table.
destruct(YbnQ entry z ws(strlit "ws")tab hp 40 YclS EntryWs W ltac:(reflexivity)Before Table Store)as((Slot&Room&Empty) &G&_).
destruct(YclM z tab hp YclS Low ltac:(vm_compute;intuition congruence)Empty)as(item&Address&Size&_&Ready).
exists z,hp,item;split.
- eapply reached_child;[exact Post|apply seq_right_run;exact Store].
- split;[exists last;exact(conj RunBlock End)|].
destruct Table as(Ptr&Al&Span&_).
split;[unfold Yn;rewrite G;exact Ptr|split;[exact Al|split;[exact Span|]]].
split;[now rewrite G|exact(conj Slot(conj Address(conj Size Ready)))].
Qed.
Definition YbY {F}(s:state 64 F)hp ws item:=FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ Yao s ws 32(Yq item) /\ Yav item=32/\w2n ws+40<=w2n(Yq item) /\ YaC s hp item.
Lemma YclW {F}(s t:state 64 F)hp ws item ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YbY s hp ws item ->evaluate(YP2,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws item.
Proof.
intros M H Limit(Ws& (Domain&Pointer) &Size&Older&Ready)Run.
pose proof(Y4z s t YP2 _(w2n hp)ltac:(vm_compute;reflexivity)M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run(or_intror(ex_intro _ ret eq_refl)))as Credit.
destruct Credit as(stop&Ptr&Grow&Max).
assert(WordFrame:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below.
apply(YcQX(strlit "bs")80 YCc ltac:(discriminate)ltac:(reflexivity)YbnL s t a ret M(ex_intro _ hp(conj H(conj Below Limit)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:keeps_key(strlit "ws")YTR YP2=true)by(vm_compute;reflexivity).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(Yap _ _ world_state_unchanged_by_tables(YP2,s)(proj1 M)Keep _ _ Run);exact Ws|].
split.
- split;[now rewrite Dom|unfold Yj in*;rewrite WordFrame;[exact Pointer|]].
assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header))as Room.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf3 s t hp stop _ _ _(table_lanes item)_ Contents Grow Width eq_refl Dom Byte _).
intros b len a Region Cell;apply WordFrame.
pose proof(YhH s hp _ _ _ _ Contents Base Wide b len Region)as(_&_&Fit).
unfold YA in Cell;lia.
Qed.
End Qcx.
Module QaWI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax Qad Qam QN QT QU Qbc QaZ Qaa Qdc QaM QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition hash_store(off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.
Local Lemma YclX {F}(s t:state 64 F)base digest ret:Ya s(strlit "nd")base ->Ya s(strlit "hash")digest ->w2n base+32<=dimword 64 ->evaluate(YaAP guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0))) (Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)= (Some(panSem.Return ret),t))in Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Put&R1).
destruct(YcY _ _ _ _ _ _ R1)as(v&Put8&R2).
destruct(YcY _ _ _ _ _ _ R2)as(w&Put16&R3).
destruct(YcY _ _ _ _ _ _ R3)as(z&Put24&Exit).
pose proof(Ybh _ _ _(n2w 0)Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(YbS s u _(Const(n2w 0))_(n2w 0)Address eq_refl Put)as(_&Tag&_).
destruct(Ybl _ _ _ _ Put)as(Lu&_).
destruct(Ybl _ _ _ _ Put8)as(Lv&_).
destruct(Ybl _ _ _ _ Put16)as(Lw&_).
assert(U:Ya u(strlit "nd")base)by(unfold Ya;rewrite Lu;exact Nd).
assert(V:Ya v(strlit "nd")base)by(unfold Ya;rewrite Lv,Lu;exact Nd).
assert(W:Ya w(strlit "nd")base)by(unfold Ya;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn[loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(YbS u v _(Const(n2w 0))_(n2w 0) (Ybh _ _ _(n2w 8)U)eq_refl Put8)as(_&_&Keep8).
destruct(YbS v w _(Const(n2w 0))_(n2w 0) (Ybh _ _ _(n2w 16)V)eq_refl Put16)as(_&_&Keep16).
destruct(YbS w z _ _ _ _(Ybh _ _ _(n2w 24)W)D Put24)as(_&_&Keep24).
rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _<-;change(memory z base=panSem.Word(n2w 0)).
rewrite Keep24,Keep16,Keep8;[exact Tag| | |];intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Theorem YclY {F}(s t:state 64 F)base digest ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->Ya s(strlit "hash")digest ->evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final& [= <-] &Look&Call&Tail& ->).
unfold lookup_code in Look;rewrite C,Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u(n2w 32)val C eq_refl Call)as(addr&Hp&Room&High& -> &_&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(memory final base=panSem.Word(n2w 0)).
apply(YclX entry final base digest ret).
- apply YaT.
- apply Yat;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt Yy);lia.
- exact Tail.
Qed.
End QaWI.
Module QaWJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qas QhC Qa1 Qax.
Open Scope N_scope.
Import Q8U.
Local Opaque Yi evaluate.
Import QtE Qa0a Q0y.
Import Qa0x Qa0y QrZ.
Import Parameters.
Import Qa73 Qa11 QaWI.
Definition YclZ {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0).
Theorem Ycla {F} (s t:state 64 F)hp fp sp out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->YclZ t out.
Proof.
intros M Ptr O E;unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&y&_&B& ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(YaG6 _ _ _ _ start y out(proj1 M)B)as(args&pc&ls&rt&v&z&_&L&Run&Rest).
set(input:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YYk _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaFe _ _ _ _ input z v L(proj1 M)Run)as(tag&hash&len&total& ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y6f in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y8x _ _ _ _ _ _ _ Inline)as(w&x&sz&h& [= <-] &_&_& [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply Y6f in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y8x _ _ _ _ _ _ _ Empty)as(w&x&sz&h& [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as<-;contradiction. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ybd _ _ _ _ _ _ _ _ DB)as(vs&b&locals0&sh&val0&looked&a&_&DBL&DBR&Cont& ->).
rewrite C in DBL;pose proof(YaFl _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in*end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y6f in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y8x _ _ _ _ _ _ _ Hit)as(w&x&sz&h& [= <-] &_&_&H& -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as<-.
intros ptr Eq _;discriminate Eq. }
destruct(Ybd _ _ _ _ _ _ _ _ Miss)as(argsH&pcH&lsH&rtH&node&alloc&final&Hargs&LH&Alloc&Ret& ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as<-.
destruct PostDB as(Map&_&P&Low&High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YaG7 hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP Yi(strlit "node_new_hashed")=Some([(strlit "hash",One)],(Yh guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(YclY st alloc hp hash node Code(proj1 P) (proj1(proj2 O))eq_refl Alloc)end. }
destruct Fresh as(-> &Room&Limit&_&Outside).
destruct(Y8x _ _ _ _ _ _ _ Ret)as(w&x&sz&h& [= <-] &X& [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as<-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End QaWJ.
Module QaWK.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaVR QaP Qf8 QyZ Qaa.
Open Scope N_scope.
Local Lemma Yclb kind off:YTk kind=Some off ->off+16<=YcX kind.
Proof. destruct kind;cbn[YTk YcX];intro E;try discriminate E;injection E as<-;lia. Qed.
Theorem Y8j(before after:word 64->word_lab 64) (base:word 64)lo hi kinds live:Yjl(w2n base)live kinds ->holds(YLf lo hi kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) ->holds(YLf lo hi kinds live)after.
Proof.
intros(Fit&_)Values Frame n off In At.
pose proof(Yclb(kinds n)off At)as Slot.
pose proof(Fit n In)as Bound.
assert(P:w2n(n+n2w off)%w+8<=w2n base).
{ rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Q:w2n(n+n2w(off+8))%w+8<=w2n base).
{ rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
change(Ycij lo hi off(theWord(after(n+n2w off)%w)) (theWord(after(n+n2w(off+8))%w))).
rewrite(Frame _ P),(Frame _ Q);exact(Values n off In At).
Qed.
Theorem Yclc(before after:word 64->word_lab 64) (base:word 64)lo hi kinds live kind:Yjl(w2n base)live kinds ->holds(YLf lo hi kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) -> (forall off,YTk kind=Some off ->Ycij lo hi off(theWord(after(base+n2w off)%w)) (theWord(after(base+n2w(off+8))%w))) ->holds(YLf lo hi(Yf4 kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Layout Values Frame Value.
pose proof(Y8j before after base lo hi kinds live Layout Values Frame)as Old.
intros n off[In| ->]At.
- assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit&_);specialize(Fit base In).
destruct(kinds base);cbn[YcX]in Fit;lia. }
unfold Yf4 in At;destruct(decide _)as[E|_];[contradiction|exact(Old n off In At)].
- apply Value;unfold Yf4 in At;destruct(decide _)as[_|Ne];[exact At|contradiction].
Qed.
Lemma Ycld(m:word 64->word_lab 64)base lo hi ptr len:m(base+n2w 48)%w=panSem.Word ptr ->m(base+n2w 56)%w=panSem.Word len ->lo<=w2n ptr ->w2n ptr+w2n len<=hi ->forall off,YTk leaf_block=Some off ->Ycij lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros P Len L U off At;cbn[YTk]in At;injection At as<-.
change(48+8)with 56;rewrite P,Len;right;exact(conj L U).
Qed.
Lemma Ycle(m:word 64->word_lab 64)base lo hi:m(base+n2w 168)%w=panSem.Word(n2w 0) ->forall off,YTk branch_block=Some off ->Ycij lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros Zero off At;cbn[YTk]in At;injection At as<-.
change(160+8)with 168;rewrite Zero;left;split;reflexivity.
Qed.
End QaWK.
Module QaWL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qa0a QxW QQ QZ Qc8 QU QhI.
Open Scope N_scope.
Definition Yclf table i off:exp 64:=if off=? 0 then Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)]]else Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)];Const(n2w off)].
Definition Yclg table i:= [panLang.Load One(Yclf table i 0);panLang.Load One(Yclf table i 8)].
Lemma Yclh {F}(s:state 64 F)table arr i:Ya s table arr ->eval s(Yclf table i 0)=Some(ValWord(Yn3 arr(n2w i))) /\ eval s(Yclf table i 8)=Some(ValWord(Yn3 arr(n2w i)+n2w 8)%w).
Proof.
intro A;unfold Yclf;cbn[N.eqb eval extra.OPT_MMAP];rewrite !A.
unfold Yn3,YgW.
change(Some(ValWord(arr+(n2w i*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w i*n2w 16)%w) /\ Some(ValWord(arr+(n2w i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w i*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.
Theorem Ycli {F}(s t:state 64 F)table arr i count lo hi args YsP ls shape out:mapped s ->Ya s table arr ->Ysv s arr count lo hi ->i<count ->hi<dimword 64 ->extra.OPT_MMAP(eval s)(Yclg table i)=Some args ->lookup_code(code s)(strlit "rlp_item")args=Some(YsP,(ls,shape)) ->evaluate(YsP,set_locals ls(dec_clock s))=(Some(panSem.Return out),t) ->exists tag payload size total,out=panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total] /\ lo<=w2n payload/\w2n payload+w2n size<=hi.
Proof.
intros Map A Desc Index Ceiling Args Lookup Run.
destruct(Desc i Index)as(src&bytes& (Ptr&Len) &Low&_&Span).
destruct(Yclh s table arr i A)as(P&L).
unfold Yclg in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yclf table i 0)))as[a|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yclf table i 8)))as[b|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yhi _ _ _ R)as(p& ->);destruct(Yhi _ _ _ S)as(n& ->).
pose proof(Ym0 _ _ _ _ P R)as W;rewrite Ptr in W;injection W as<-.
pose proof(Ym0 _ _ _ _ L S)as W;rewrite Len in W;injection W as<-.
rewrite(proj1 Map)in Lookup.
destruct(YaAp src bytes out hi(YaAo src bytes YsP ls shape(dec_clock s)t out Map Lookup Run)Span Ceiling)as(tag&payload&size&total&Result&Above&_&_&_&Fit).
exists tag,payload,size,total;split;[exact Result|split;lia].
Qed.
End QaWL.
Module QaWM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaKK Qax Qad QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yclj {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1) /\ memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len.
Proof.
intros C Hp Nibble Nibbles P L Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&allocated&last&Args&Look&Alloc&Tail& ->).
change(Some[ValWord(n2w 64:word 64)]=Some args)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(allocate_entry:=st)in Alloc end.
destruct(YdU allocate_entry allocated(n2w 64)val C eq_refl Alloc)as(base&Base&_&_& -> &_&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Hp in Base;injection Base as<-.
set(fields:=set_var(strlit "nd")(ValWord hp)(set_locals(locals s)allocated))in Tail.
assert(D:Ya fields(strlit "nd")hp)by(unfold fields,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keep:forall k,k<>strlit "nd" ->FLOOKUP(locals fields)k=FLOOKUP(locals s)k).
{ intros k Other;unfold fields;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence. }
exact(YcDO fields last hp nib nlen ptr len ret D ltac:(unfold Ya;rewrite Keep by discriminate;exact Nibble)ltac:(unfold Ya;rewrite Keep by discriminate;exact Nibbles)ltac:(unfold Ya;rewrite Keep by discriminate;exact P)ltac:(unfold Ya;rewrite Keep by discriminate;exact L)Tail).
Qed.
End QaWM.
Module QaWN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa17 QaWL QxW QtE Qas QrZ Qax QaWM QU Qam QaH QaM QQ Qa6 QGj QT QN Q2z.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yclk:prog 64:=match YaH3 with DecCall _ _ _ _ b=>b|_=>Skip end.
Local Example leaf_item_binding:YaH3=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item") (Yclg(strlit "arr")1)Yclk.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)], (Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ycll {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ysv s arr 2 lo hi ->hi<dimword 64 ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(YaH3,s)=(Some(panSem.Return out),t) ->exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\ memory t(hp+n2w 48)%w=panSem.Word ptr/\memory t(hp+n2w 56)%w=panSem.Word len/\ lo<=w2n ptr/\w2n ptr+w2n len<=hi/\memory t hp=panSem.Word(n2w 1).
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YaH7 s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)as(Returned&_&_).
rewrite leaf_item_binding in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&rt&val&parsed&last&Args&Look&Parse&Tail& ->).
destruct(Ycli s parsed(strlit "arr")arr 1 2 lo hi args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)as(tag&ptr&len&total& -> &Lo&Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QtE.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YYk _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)as(Mapped&Ordered&Pointers&_&_).
unfold Yclk in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(values&leaf&le&sh&result&made&last' &Values&Lookup&Construct&Finish& ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as<-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY|+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len) |+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path/\Ya make(strlit "nlen")path_len/\ Ya make(strlit "vptr")ptr/\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A&B&X&Y).
pose proof(Yclj make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as(_&Ptr&Len).
pose proof(YcHy make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:Yzs(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Y3C make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)as(-> &_&_&_).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p/\Ya leaf_entry(strlit "n")n)by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval&Nval).
destruct(YcY _ _ _ _ _ _ Finish)as(u&First&Next).
destruct(YcY _ _ _ _ _ _ Next)as(v&Second&Return).
destruct(Ybl _ _ _ _ First)as(Lu&_).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbS leaf_entry u _(Var Local(strlit "p"))_ _(Ybh leaf_entry _ _(n2w 8)Leaf)Pval First)as(_&_&Keep1).
destruct(YbS u v _(Var Local(strlit "n"))_ _(Ybh u _ _(n2w 16)Lf)Nf Second)as(_&_&Keep2).
pose proof(f_equal(@memory _ _) (YbVU _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite<-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QaWN.
Module QaWO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa0J Qa0K QfC QtE Qaz Qa0g QUn Qa0e QaO QU QaB QbB Qa1 QN QT QQ QaZ Qas QcT Qep.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation off_key:=(strlit "off").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation total_key:=(strlit "total").
Definition Yclm:=While Qa0J.count_guard Qa0J.count_body.
Local Lemma Ycln {F}:@YaF2 F Qa0J.count_body.
Proof.
unfold Qa0J.count_body,Yh;cbn[guestFn_rlp_list_count body].
rlp_frame_effect(@YaFD F).
Qed.
Local Lemma Yclo {F}(s t:state 64 F)count:Ya s count_key count ->evaluate(Ya7s,s)=(None,t) ->Ya t count_key(count+n2w 1)%w.
Proof.
intros Count Run.
destruct(Ya1 _ _ _ _ Run)as(u&Advance&Inc).
assert(C:Ya u count_key count).
{ unfold Ya in*;rewrite(Ybf count_key(Assign Local off_key(Op Add[Var Local off_key;Var Local total_key]))eq_refl _ _ _ Advance Logic.I);exact Count. }
destruct(YcZ _ _ _ _ Inc)as(v&Value& ->).
change(eval u(increment count_key(n2w 1))=Some v)in Value.
rewrite(Ybh _ _ _ _ C)in Value;injection Value as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yclp {F}(original s t:state 64 F)hp fp sp p rem off count:QtE.framed original s hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->Ya s off_key off ->Ya s count_key count ->w2n off<w2n rem ->w2n p+w2n rem<=w2n hp ->evaluate(Qa0J.count_body,s)=(None,t) ->exists enc len,YaBJ original(p+off)%w enc len/\ w2n off+YaBL enc<=w2n rem/\ 0<w2n len/\w2n off+w2n len<=w2n rem/\ Ya t off_key(off+len)%w/\Ya t count_key(count+n2w 1)%w.
Proof.
intros Frame P Rem Off Count Less Bound Run.
pose proof(proj1 Frame)as M.
change(evaluate(DecCall total_key One(strlit "rlp_item_total") [Op Add[Var Local ptr_key;Var Local off_key];Op Sub[Var Local len_key;Var Local off_key]]Ya7s,s)=(None,t))in Run.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Lookup&Read&Tail& ->).
assert(Sub:eval s(Op Sub[Var Local len_key;Var Local off_key])=Some(ValWord(rem-off)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Rem,Off;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(Ya7t _ _ _ _ _ P Off),Sub in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
destruct(YaBb(dec_clock s)z(p+off)%w(rem-off)%w pc ls rt val M Lookup Read)as(enc&len&Seen&Head&Val).
destruct(YaBK(dec_clock s)z(dec_clock s) (p+off)%w(rem-off)%w enc len pc ls rt val M(proj1 M)Seen Seen Lookup Read)as(_&_&Positive&Fit).
assert(Left:w2n(rem-off)%w=w2n rem-w2n off)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
rewrite Left in Head,Fit.
assert(Addr:w2n(p+off)%w=w2n p+w2n off)by(unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt hp);lia).
pose proof Frame as(_& (_&Up&Floor&_) &_& (Dom&Byte&Mem) &_).
assert(Back:YQY(dec_clock s)original(w2n hp)).
{ split;[exact(eq_sym Dom)|split;[exact(eq_sym Byte)|intros a Low;exact(eq_sym(Mem a ltac:(lia)))]]. }
assert(Seen':YaBJ original(p+off)%w enc len).
{ apply(YaBO _ _ _ _ _ _ Back(w2n_lt hp));[rewrite Addr;lia|exact Seen]. }
set(mid:=set_var total_key val(set_locals(locals s)z))in Tail.
assert(O:Ya mid off_key off)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(T:Ya mid total_key len)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Val;reflexivity).
assert(C:Ya mid count_key count)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Count).
exists enc,len;split;[exact Seen'|split;[lia|split;[exact Positive|split;[lia|split]]]].
- exact(Ycw s u total_key off_key _ ltac:(discriminate) (Ya7u mid u _ _ _ O T Tail(or_introl eq_refl))).
- exact(Ycw s u total_key count_key _ ltac:(discriminate)(Yclo mid u count C Tail)).
Qed.
Theorem Yclq {F}(original s t:state 64 F)hp fp sp p rem off i:QtE.framed original s hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->Ya s off_key(n2w off) ->Ya s count_key(n2w i) ->i<=off<=w2n rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yclm,s)=(None,t) ->exists n,item_layout original p(w2n rem)off n/\ Ya t count_key(n2w(i+N.of_nat n)) /\i+N.of_nat n<=w2n rem.
Proof.
revert s t off i;intro s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t off i Frame P Rem Off Count Rank Bound Run.
assert(NOff:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt rem);lia).
assert(G:eval s Qa0J.count_guard=Some(ValWord(if off<?w2n rem then n2w 1 else n2w 0))).
{ unfold Qa0J.count_guard;cbn[eval];rewrite Off,Rem;cbn[ValWord word_cmp];rewrite word_lo_w2n,NOff;reflexivity. }
unfold Yclm in Run at 1;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec off(w2n rem))as[Lt|Ge].
- cbn[negb]in Run;destruct(clock s=?0)eqn:Tick;[discriminate|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(Qa0J.count_body,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YaBd Qa0J.count_body eq_refl _ _ _ Step)as Exit;destruct r;contradiction||discriminate. }
destruct(Yclp original(dec_clock s)u hp fp sp p rem(n2w off)(n2w i)Frame P Rem Off Count ltac:(lia)Bound Step)as(enc&len&Seen&Head&Positive&Within&Ou&Cu).
pose proof(evaluate_clock _ _ _ _ Step)as Earlier;cbn[clock set_clock dec_clock]in Earlier.
pose proof(Ycln original(dec_clock s)u hp fp sp None Frame Step Logic.I)as Next.
assert(Pu:Ya u ptr_key p)by(unfold Ya;rewrite(Ybf ptr_key Qa0J.count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Ru:Ya u len_key rem)by(unfold Ya;rewrite(Ybf len_key Qa0J.count_body eq_refl _ _ _ Step Logic.I);exact Rem).
rewrite NOff in Head,Within;rewrite<- (n2w_w2n len),word_add_n2w in Ou.
rewrite word_add_n2w in Cu.
destruct(IH(clock u)ltac:(lia)u eq_refl t(off+w2n len)(i+1)Next Pu Ru Ou Cu ltac:(lia)Bound Run)as(n&Layout&Final&Cap).
exists(Datatypes.S n);split.
+exact(layout_item original p(w2n rem)off len enc n Seen Head Positive Within Layout).
+rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat n))with(i+1+N.of_nat n)by lia;exact(conj Final Cap).
- cbn[ValWord]in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;injection Run as<-.
assert(Eq:off=w2n rem)by lia;subst off.
exists O;split;[apply layout_end|rewrite N.add_0_r;split;[exact Count|lia]].
Qed.
Local Transparent Yi.
Local Example list_count_entry:FLOOKUP Yi(strlit "rlp_list_count")=Some([(ptr_key,One);(len_key,One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Yclr {F}(s t:state 64 F)hp fp sp p rem pc ls sh out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n p+w2n rem<=w2n hp ->lookup_code Yi(strlit "rlp_list_count")[ValWord p;ValWord rem]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->exists n,out=ValWord(n2w(N.of_nat n)) /\item_layout s p(w2n rem)0 n/\N.of_nat n<dimword 64.
Proof.
intros Map Arena Ord Bound Lookup Run.
unfold lookup_code in Lookup;rewrite list_count_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
unfold Yh in Run;cbn[guestFn_rlp_list_count body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u& [= <-] &C&_).
destruct(returned_decl _ _ _ _ _ _ _ C)as(w&z& [= <-] &D&_).
lazymatch type of D with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq Yclm(panLang.Return(Var Local count_key)),entry)=(Some(panSem.Return out),z))in D.
destruct(YdE _ _ _ _ _(fun a b w E=>no_return_sound(Yclm,a)eq_refl _ _ E w eq_refl)D)as(last&Loop&Return).
assert(Frame:QtE.framed s entry hp fp sp)by(split;[exact Map|split;[exact Ord|split;[exact Arena|split;[exact(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))|exact(fun a H=>eq_refl)]]]]).
assert(P:Ya entry ptr_key p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya entry len_key rem)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O:Ya entry off_key(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yclq s entry last hp fp sp p rem 0 0 Frame P L O N ltac:(lia)Bound Loop)as(n&Layout&Number&Cap).
rewrite N.add_0_l in Number.
pose proof(Yuw _ _ _ _ Return)as V;change(Ya last count_key(n2w(N.of_nat n)))in Number.
change(FLOOKUP(locals last)count_key=Some out)in V;unfold Ya in Number;rewrite Number in V;injection V as<-.
exists n;split;[reflexivity|split;[exact Layout|]].
pose proof(w2n_lt rem);lia.
Qed.
End QaWO.
Module QaWP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWO QhP Q52 QfC QxW QZ8 QtE Qaz QGo QUn Qas Qad QQ QU Qax Qa1 QaO QN QT Qep QGj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").
Theorem Ycls {F}(s t:state 64 F)hp fp sp p rem out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\ Ysv t hp(w2n count) (w2n p) (w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YbBD s t hp fp sp out Map Arena Ord Run)as(count&Result&CountBound&_).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&number&counted&u&Args&Look&Check&Allocate& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as<-.
rewrite(proj1 Map)in Look.
destruct(Yclr(dec_clock s)counted hp fp sp p rem pc ls sh number Map Arena Ord Bound Look Check)as(n& -> &Layout&Small).
set(size:=n2w(N.of_nat n):word 64)in*.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QtE.framed s e hp fp sp)by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YaFE _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)as(Mapped&_&Pointer&Below&_).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ybd _ _ _ _ _ _ _ _ Allocate)as(ws&b&l&rt&val&allocated&y&Bytes&Lookup&Alloc&Init& ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as<-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAp _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)as(-> &Room&_&_&Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i&z& [= <-] &Init2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off&finish& [= <-] &End& ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in*end.
change(evaluate(Seq YaBe(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)= (Some(panSem.Return out),finish))in End.
destruct(YdE _ _ _ _ _(YaCp _ YaAh eq_refl)End)as(last&Loop&Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybf array_key YaBe eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybf count_key YaBe eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(Yuw _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YQY(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
destruct Below as(D&B&Low).
pose proof Ord as(_&Up&Floor&_).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yac hp(n2w(w2n size*16))));lia. }
pose proof(YaBh(dec_clock s)p(w2n rem)0 n Layout entry hp 0(N.of_nat n) (w2n p) (w2n p+w2n rem)Code Mem ltac:(intros j Bad;lia) (N.le_refl _) (N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own&_).
exists size;split;[exact Result|rewrite Size].
pose proof(YbVU _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
intros j Index;destruct(Own j Index)as(src&bytes&Cells&Range).
exists src,bytes;split;[|exact Range].
unfold descriptor in*;change(memory finish(Yn3 hp(n2w j))=panSem.Word src/\ memory finish(Yn3 hp(n2w j)+n2w 8)%w=panSem.Word bytes).
now rewrite LastMemory.
Qed.
End QaWP.
Module QaWQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa14 QaWP Q52 QxW QhP Qas Qad QQ Qax QU QT QN Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yclt:prog 64:=match list_site with DecCall _ _ _ _(Dec _ _ _ b)=>b|_=>Skip end.
Definition Yclu:prog 64:=DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices") [RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))Yclt).
Local Example witness_list_binding_shape:list_site=Yclu.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example list_slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma list_slice_call_args(data rem:word 64):lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=Some(Yh guestFn_rlp_list_to_slices, (FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with|- (if ?test then _ else _)=_=>assert(Check:test=true)by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);rewrite Check;reflexivity end.
Qed.
Theorem Yclv {F}(s t:state 64 F)hp fp sp tag data len total lo hi out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord total]) ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<=w2n hp ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->exists(count:word 64)(entry final:state 64 F),mapped entry/\YaGT s entry hp fp sp(w2n count) /\ Ya entry(strlit "arr")hp/\Ysv entry hp(w2n count)lo hi/\ (forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\ globals t=globals final/\memory t=memory final/\ ((count=n2w 2/\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/ (count=n2w 17/\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord Item Low Fit Cap Run.
rewrite witness_list_binding_shape in Run;unfold Yclu in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&body&ls&sh&val&sliced&last&Args&Lookup&Slice&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Item in Args;change(Some[ValWord data;ValWord len]=Some args)in Args.
injection Args as<-.
rewrite(proj1 Map),list_slice_call_args in Lookup;injection Lookup as<- <- <-.
lazymatch type of Slice with evaluate(_,?u)=_=>set(slicer:=u)in Slice end.
set(Fields:=FEMPTY|+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)).
assert(Env:locals slicer=Fields)by reflexivity.
assert(P:Ya slicer(strlit "p")data)by(unfold Ya;rewrite Env;unfold Fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:Ya slicer(strlit "len")len)by(unfold Ya;rewrite Env;unfold Fields;rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycls slicer sliced hp fp sp data len val Map Arena Ord P N ltac:(lia)Slice)as(count& -> &Rows).
destruct(YbBD slicer sliced hp fp sp _ Map Arena Ord Slice)as(c2&Eq&_&Frame);injection Eq as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(arr&final&Read&Dispatch& ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as<-.
lazymatch type of Dispatch with evaluate(_,?u)=_=>set(entry:=u)in*end.
assert(Sl:FLOOKUP(locals entry)(strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count]))by(unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped entry)by exact(YI _ _ _ _ Slice Map).
pose proof(YaGv entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(A:Ya entry(strlit "arr")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists count,entry,final;split;[exact Me|split;[exact Frame|split;[exact A|split;[|split; [|exact(conj eq_refl(conj eq_refl Choice))]]]]].
- intros j J;destruct(Rows j J)as(p&n&Cell&Min&Nz&Max).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros k Diff1 Diff2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide(strlit "arr"=k)),(decide(strlit "sl"=k));congruence.
Qed.
Import Qa1C Qa0b QrZ QtE.
Theorem Yclw {F}(s t:state 64 F)hp fp sp ptr rem lo hi out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) -> (out=YaHY/\YaH t hp fp sp) \/exists(count:word 64)(entry final:state 64 F),let next:=Yac hp(n2w(w2n count*16))in mapped entry/\YaH entry next fp sp/\YbA next fp sp/\ w2n hp+w2n count*16<=w2n next/\ Ya entry(strlit "arr")hp/\Ysv entry hp(w2n count)lo hi/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")rem/\ memory t=memory final/\globals t=globals final/\ ((count=n2w 2/\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/ (count=n2w 17/\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold Yh in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&last&_&It& ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err&finish&_&Err& ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in*end.
destruct(YaG6 _ _ _ _ start finish _(proj1 Map)Err)as(args&body&ls&rt&value&parsed&Args&Look&Parse&Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as<-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:QtE.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YaHW _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)as(Mapped&Order&Pointers&_&_).
destruct(YaAu ptr rem value(YaAt ptr rem body ls rt(dec_clock start)parsed value Map Look Parse)ltac:(pose proof(w2n_lt hp);lia))as(tag&data&len& -> &Lo&Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]) (set_locals(locals start)parsed))in Tail.
destruct(YaHZ _ _ before finish out(proj1 Mapped)Tail)as[(Returned& ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yclv before finish hp fp sp tag data len rem lo hi out Mapped Pointers Order Item ltac:(lia)ltac:(lia)Cap List)as(count&entry&final&M& (Size&Ap&Op&_) &Arr&Rows&Keep&Gl&Mem&Choice).
assert(Pe:Ya entry(strlit "p")ptr)by(unfold Ya;rewrite Keep by discriminate;unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:Ya entry(strlit "n")rem)by(unfold Ya;rewrite Keep by discriminate;unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj Mem(conj Gl Choice)))))))))).
Qed.
End QaWQ.
Module QaWR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa73 QxW Qaa QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yclx {F}(s t:state 64 F)arr count hp lo hi:YNy s t hp ->w2n arr+16*count<=w2n hp ->Ysv s arr count lo hi ->Ysv t arr count lo hi.
Proof.
intros Old Fit Rows j J;destruct(Rows j J)as(p&n&Cell&Span).
exists p,n;split;[|exact Span].
unfold descriptor in*;rewrite !Old;[exact Cell| |].
- rewrite(proj2(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(YAB arr j 8)),Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import extra.
Import Ast.
End QaWR.
Module QaWS.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qas Qad Qax Qaa Qa14 Qa17 Qa75 Qa1A QdA Qa16 QrZ Qa6 QkS QaWR QxW Qa73 QaKR Q8t.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycly {F}(s:state 64 F)q arr count lo hi:=memory s(q+n2w 24)%w=panSem.Word arr/\Ysv s arr count lo hi.
Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:List.Forall(fun x:N*word 64=>fst x<dimword 64)writes -> (forall old,offset_value writes 24 old=panSem.Word arr) ->store_trace s q(YtD q)writes program ->evaluate(program,s)=(Some(panSem.Return out),t) ->memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(YaAU s s t _ _ _ _ out eq_refl Trace Run)as(_&_&Writes).
rewrite Writes,YVJ;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma Yclz {F}(s t:state 64 F)hp fp sp br arr ptr len out:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->exists q,out=YtD q/\ memory t(q+n2w 16)%w=panSem.Word br/\memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7w(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->out=YtD q/\ (memory u(q+n2w 16)%w=panSem.Word br/\memory u(q+n2w 24)%w=panSem.Word arr) /\ forall a,Yx2 q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec2")q/\Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(Q&B&A&Ps&Ns).
destruct(YaAc entry u q br arr ptr len out Q B A Ps Ns Fit Tail)as(Val&_&_&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(YaFQ entry u q br arr ptr len out Q B A Ps Ns Tail).
- exact(descriptor_field_write entry u q(YaAV br arr ptr len)arr _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAX _ _ _ _ _ _ Q B A Ps Ns)Tail). }
destruct(YaHL(strlit "rec2")s t hp fp sp out _ C Ptr O Ready Run)as(q&u&Val&Mem&Slots&_).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.
Theorem Ycm0 {F}(s t:state 64 F)hp fp sp arr ptr len lo hi out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+272<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->Ysv s arr 17 lo hi ->evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->exists q,out=YtD q/\Ycly t q arr 17 lo hi/\ memory t(q+n2w 16)%w=panSem.Word hp/\ memory t hp=panSem.Word(n2w 3) /\ (forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)).
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(Yb76 s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Alloc&Tail& ->).
assert(Lookup:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGo input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as Fresh.
destruct(YcDb input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as(Tag&Zero).
destruct(YaG0 input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
destruct Fresh as(-> &Room&_&_&_).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "br")hp/\Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(B&Arr&Ps&Ns).
assert(Code:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(Yclz entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)as(q&Val&Node&Desc).
pose proof(Yb75 entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split]]].
- exact Desc.
- exact(Yclx s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+exact(Zero i ltac:(lia)).
+rewrite Yo by(pose proof(w2n_lt(Yac hp(n2w 176)));lia);lia.
Qed.
Theorem Ycm1 {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->Ysv s arr 2 lo hi ->evaluate(YaH4,s)=(Some(panSem.Return out),t) ->exists q,out=YtD q/\Ycly t q arr 2 lo hi/\ memory t(q+n2w 8)%w=panSem.Word(n2w 1).
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(Yb77 s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7w(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=YtD q/\ (memory u(q+n2w 24)%w=panSem.Word arr/\memory u(q+n2w 8)%w=panSem.Word(n2w 1)) /\ forall a,Yx2 q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q/\Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")ptr/\Ya entry(strlit "n")len/\ FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(Q&A&Ps&Ns&Word).
destruct(YaAd entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)as(Val&_&Tag&Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YaAW arr ptr len path plen)arr _ out ltac:(repeat constructor)ltac:(reflexivity) (YaAY _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- exact Tag. }
destruct(YaHL(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)as(q&u&Val&Mem& (Field&Tag) &_).
exists q;split;[exact Val|split;[split|rewrite Mem;exact Tag]].
- rewrite Mem;exact Field.
- exact(Yclx s t arr 2 hp lo hi Keep Space Rows).
Qed.
End QaWS.
Module QaWT.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Q8U QaWS QxW QyZ QaP Qaa.
Open Scope N_scope.
Definition YXA(frame:witness_frame):N:=match frame with ExtensionFrame=>2|BranchFrame _=>17 end.
Definition Ycm2 {F}(s:state 64 F)kinds(live:word 64->Prop) (at_record:word 64)frame:=match frame with|ExtensionFrame=>True|BranchFrame _=>exists br,live br/\kinds br=branch_block/\ memory s(at_record+n2w 16)%w=panSem.Word br end.
Fixpoint active_witness_records {F}(s:state 64 F) (hp:word 64)lo hi kinds live(top:word 64) (frames:list witness_frame):Prop:=match frames with|[]=>True|frame::rest=>exists arr prev,w2n arr+16*YXA frame<=w2n hp/\ Ycly s top arr(YXA frame)lo hi/\ Ycm2 s kinds live top frame/\ memory s top=panSem.Word prev/\active_witness_records s hp lo hi kinds live prev rest end.
Fixpoint active_witness_record_cell(m:Yxe) (top:word 64) (frames:list witness_frame) (addr:word 64):Prop:=match frames with|[]=>False|_::rest=>addr=top \/addr=(top+n2w 16)%w \/addr=(top+n2w 24)%w \/exists prev,m top=panSem.Word prev/\active_witness_record_cell m prev rest addr end.
Theorem Ycm3 {F}(s t:state 64 F)old_heap new_heap lo hi kinds live kinds' live' top frames:active_witness_records s old_heap lo hi kinds live top frames ->w2n old_heap<=w2n new_heap -> (forall n,live n ->live' n/\kinds' n=kinds n) -> (forall a,w2n a+8<=w2n old_heap ->memory t a=memory s a) -> (forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->active_witness_records t new_heap lo hi kinds' live' top frames.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Grow Live Heap Scratch;[exact Logic.I|].
destruct Active as(arr&prev&Extent& (Pointer&Rows) &Branch&Link&Tail).
exists arr,prev;split;[lia|split].
- split.
+rewrite Scratch;[exact Pointer|right;right;left;reflexivity].
+intros i I;destruct(Rows i I)as(q&n&Cell&Span).
exists q,n;split;[|exact Span].
destruct Cell as(A&B);unfold descriptor;split.
*rewrite Heap;[exact A|rewrite(proj1(YAB arr i 8)),Yo by(pose proof(w2n_lt old_heap);lia);lia].
*rewrite Heap;[exact B|rewrite(proj2(YAB arr i 8)),Yo by(pose proof(w2n_lt old_heap);lia);lia].
- split.
+destruct frame as[|slot];[exact Logic.I|].
destruct Branch as(br&Old&Kind&P);destruct(Live br Old)as(New&Types).
exists br;split;[exact New|split;[congruence|]].
rewrite Scratch;[exact P|right;left;reflexivity].
+split.
*rewrite Scratch;[exact Link|left;reflexivity].
*apply(IH prev Tail Grow Live Heap);intros a Seat;apply Scratch;right;right;right.
exists prev;exact(conj Link Seat).
Qed.
Lemma Ycm4 {F}(s:state 64 F)hp lo hi kinds live top rest j j':active_witness_records s hp lo hi kinds live top(BranchFrame j::rest) ->active_witness_records s hp lo hi kinds live top(BranchFrame j'::rest).
Proof. exact(fun A=>A). Qed.
Theorem Ycm5 top frames(m:Yxe)floor ceiling a:witness_chain m floor ceiling top frames ->ceiling<=dimword 64 ->active_witness_record_cell m top frames a ->floor<=w2n a/\w2n a+8<=ceiling.
Proof.
revert top floor;induction frames as[|frame rest IH];intros top floor Chain Limit Cell;[contradiction|].
destruct Chain as(_&Low&High&_&prev&Link&Tail).
destruct Cell as[->|[->|[->|(next&W&Later)]]].
- lia.
- rewrite Yo by lia;lia.
- rewrite Yo by lia;lia.
- rewrite Link in W;injection W as<-.
destruct(IH prev(w2n top+88)Tail Limit Later);lia.
Qed.
Theorem Ycm6(m:Yxe)top frame rest floor ceiling a off:witness_chain m floor ceiling top(frame::rest) ->ceiling<=dimword 64 ->active_witness_record_cell m top(frame::rest)a ->(off=32 \/off=40 \/off=80) ->a<>(top+n2w off)%w.
Proof.
intros(_&Low&High&_&prev&Link&Tail)Limit Observe Metadata Eq.
assert(Small:off<88)by(destruct Metadata as[->|[->| ->]];lia).
assert(W:w2n(top+n2w off)%w=w2n top+off)by(apply Yo;lia).
apply(f_equal w2n)in Eq;rewrite W in Eq.
destruct Observe as[->|[->|[->|(next&Current&Older)]]].
- destruct Metadata as[->|[->| ->]];lia.
- rewrite Yo in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Yo in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Link in Current;injection Current as<-.
destruct(Ycm5 prev rest m(w2n top+88)ceiling a Tail Limit Older);lia.
Qed.
End QaWT.
Module QaWU.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaWT Q8U Qaa QyZ QaP.
Open Scope N_scope.
Definition YDE(lo hi:N)kinds(live:word 64->Prop) :=forall node,live node ->w2n node+YcX(kinds node)<=lo \/hi<=w2n node.
Definition Ycm7(floor:N) (old new:word 64->Prop) :=forall node,new node ->old node \/floor<=w2n node.
Lemma Ycm8 lo hi floor kinds old kinds' live:YDE lo hi kinds old ->hi<=floor ->Ycm7 floor old live -> (forall n,old n ->kinds' n=kinds n) ->YDE lo hi kinds' live.
Proof.
intros SeparatedRanges Hi Fresh Kind n In.
destruct(Fresh n In)as[Was|Above];[rewrite Kind by exact Was;apply SeparatedRanges,Was|right;lia].
Qed.
Lemma Ycm9 lo hi limit kinds live node addr off:Yjl limit live kinds ->limit<=dimword 64 ->live node ->off+8<=YcX(kinds node) ->YDE lo hi kinds live ->lo<=w2n addr ->w2n addr+8<=hi ->addr<>(node+n2w off)%w.
Proof.
intros(Fit&_)Limit In Room SeparatedRanges Low High Eq.
apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(specialize(Fit node In);lia).
destruct(SeparatedRanges node In);lia.
Qed.
Fixpoint separated_record_arrays(mem:Yxe) (top:word 64)frames kinds live:Prop:=match frames with|[]=>True|f::rest=>exists arr prev,mem(top+n2w 24)%w=panSem.Word arr/\mem top=panSem.Word prev/\ YDE(w2n arr)(w2n arr+16*YXA f)kinds live/\ separated_record_arrays mem prev rest kinds live end.
Theorem YcmA {F}(s t:state 64 F)hp lo hi kinds live kinds' more top frames:active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Ycm7(w2n hp)live more -> (forall n,live n ->kinds' n=kinds n) -> (forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->separated_record_arrays(memory t)top frames kinds' more.
Proof.
revert top;induction frames as[|f rest IH];intros top Active Sep Fresh Kind Keep;[exact Logic.I|].
destruct Active as(arr&prev&Fit& (Arr&Rows) &Branch&Link&Tail).
destruct Sep as(arr' &prev' &Arr' &Link' &SeparatedRanges&Rest).
rewrite Arr in Arr';injection Arr' as ->.
rewrite Link in Link';injection Link' as ->.
exists arr',prev';split;[rewrite Keep;[exact Arr|right;right;left;reflexivity]|].
split;[rewrite Keep;[exact Link|now left]|].
split.
- exact(Ycm8 _ _ _ _ _ _ _ SeparatedRanges Fit Fresh Kind).
- apply(IH prev' Tail Rest Fresh Kind).
intros a Seat;apply Keep;right;right;right;exists prev';exact(conj Link Seat).
Qed.
End QaWU.
Module QaWV.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qa78 QaWJ Qa11 Qas QQ QaP QyZ QaL5 QwY QaVR QaWK Qf8 Qaa Qp9 QT QaWU.
Open Scope N_scope.
Definition Yj0 {F}(s:state 64 F) (hp:word 64)lo hi kinds live:=Yjl(w2n hp)live kinds/\ holds(Yk8 kinds live)(memory s) /\ holds(YLf lo hi kinds live)(memory s).
Theorem Y8i(before after:Yxe) (base:word 64)kinds live:Yjl(w2n base)live kinds ->holds(Yk8 kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) ->holds(Yk8 kinds live)after.
Proof.
intros(Fit&_)Graph Frame;apply(holds_local _ before after);[|exact Graph].
intros a(node&In&At);apply Frame.
pose proof(Fit node In)as Bound.
destruct At as[->|Field].
- destruct(kinds node);cbn[YcX]in Bound;lia.
- destruct(kinds node)eqn:Kind;cbn[YcX]in Bound;try contradiction.
+subst a;rewrite Yo by(pose proof(w2n_lt base);lia);lia.
+destruct Field as(i&Small& ->);unfold slot_address.
rewrite Yo by(pose proof(w2n_lt base);lia);lia.
Qed.
Theorem YcmB(before after:Yxe) (base:word 64)next lo hi kinds live kind:Yjl(w2n base)live kinds ->w2n base+YcX kind<=next ->holds(Yk8 kinds live)before ->holds(YLf lo hi kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) ->after base=panSem.Word(YmH kind) ->YDD(fun n=>live n \/n=base)kind after base -> (forall off,YTk kind=Some off ->Ycij lo hi off(theWord(after(base+n2w off)%w))(theWord(after(base+n2w(off+8))%w))) ->let more:=fun n=>live n \/n=base in let ks:=Yf4 kinds base kind in Yjl next more ks/\holds(Yk8 ks more)after/\ holds(YLf lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag NewEdges NewValue more ks.
split;[apply YcI1;[exact Layout|exact Extent]|split].
- pose proof(Y8i before after base kinds live Layout Graph Keep)as Old.
intros n[In| ->].
+assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit&_);specialize(Fit base In).
destruct(kinds base);cbn[YcX]in Fit;lia. }
unfold ks,Yf4;destruct(decide _)as[E|_];[contradiction|].
destruct(Old n In)as(Item&Edges);split;[exact Item|].
apply(YcIE live more);[intros x H;left;exact H|exact Edges].
+unfold ks,Yf4;destruct(decide _)as[_|Ne];[|contradiction].
split;[rewrite Tag;reflexivity|exact NewEdges].
- exact(Yclc before after base lo hi kinds live kind Layout Values Keep NewValue).
Qed.
Theorem YcmC(before after:Yxe) (base:word 64)next lo hi kinds live:Yjl(w2n base)live kinds ->w2n base+32<=next ->holds(Yk8 kinds live)before ->holds(YLf lo hi kinds live)before -> (forall a,w2n a+8<=w2n base ->after a=before a) ->after base=panSem.Word(n2w 0) ->let more:=fun n=>live n \/n=base in let ks:=Yf4 kinds base hashed_block in Yjl next more ks/\holds(Yk8 ks more)after/\ holds(YLf lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag.
exact(YcmB before after base next lo hi kinds live hashed_block Layout Extent Graph Values Keep Tag Logic.I(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.
Theorem YcmD {F}(s t:state 64 F) (hp fp sp child:word 64)lo hi kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->holds(YLf lo hi kinds live)(memory s) ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->exists next ks more,YaH t next fp sp/\YbA next fp sp/\ Yjl(w2n next)more ks/\holds(Yk8 ks more)(memory t) /\ holds(YLf lo hi ks more)(memory t) /\YfG more child/\ (forall n,live n ->more n/\ks n=kinds n) /\Ycm7(w2n hp)live more.
Proof.
intros M Arena Order Layout Graph Values Run.
destruct(Yb7F s t hp fp sp _ M Arena Order Run)as(Frame&Child).
pose proof(Ycla s t hp fp sp _ M Arena Order Run)as Tag.
destruct(YaGA s t hp fp sp _ M Arena Order Run)as(next&Grow&NextOrder&NextArena&_&Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+destruct Layout as(A&B);split;[intros n In;specialize(A n In);lia|exact B].
+exact(conj(Y8i _ _ hp _ _ Layout Graph Frame) (conj(Y8j _ _ hp lo hi _ _ Layout Values Frame) (conj(or_introl eq_refl)(conj(fun n In=>conj In eq_refl)(fun n In=>or_introl In))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p&E&Fit)|(p&bytes&hash&E)];[injection E as<-;exact Fit|discriminate E]. }
destruct(YcmC(memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room Graph Values Frame(Tag hp eq_refl Nonzero))as(Blocks&Structure&Payload).
exists next,(Yf4 kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+intros n In;split;[now left|].
unfold Yf4;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit&_);specialize(Fit hp In);destruct(kinds hp);cbn[YcX]in Fit;lia.
+intros q[In| ->];[now left|right;lia].
Qed.
End QaWV.
Module QaWW.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaWV QaWU QyZ QaVR QaP QwY Qf8 Qaa Qqd.
Open Scope N_scope.
Theorem YcmE {F}(s t:state 64 F) (hp:word 64)floor lo hi kinds live:Yj0 s hp lo hi kinds live ->YDE 0 floor kinds live -> (forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yj0 t hp lo hi kinds live.
Proof.
intros(Layout&Graph&Values)Sep Keep.
assert(Lower:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[YcX]in Bad;lia. }
assert(W:forall node off,live node ->off+8<=YcX(kinds node) ->memory t(node+n2w off)%w=memory s(node+n2w off)%w).
{ intros node off In Fit.
pose proof(proj1 Layout node In)as Bound;pose proof(Lower node In)as Low.
assert(Address:w2n(node+n2w off)%w=w2n node+off)by(apply Yo;pose proof(w2n_lt hp);lia).
apply Keep;rewrite Address;lia. }
split;[exact Layout|split].
- intros node In;destruct(Graph node In)as(Tag&Edges);split.
+rewrite Keep;[exact Tag|exact(Lower node In)|].
pose proof(proj1 Layout node In)as Fit;destruct(kinds node);cbn[YcX]in Fit;lia.
+destruct(kinds node)eqn:Kind;cbn[YDD]in*;try exact Logic.I.
*rewrite W;[exact Edges|exact In|rewrite Kind;reflexivity].
*intros slot B;unfold YkV,slot_address;rewrite W.
-- exact(Edges slot B).
-- exact In.
-- rewrite Kind;cbn[YcX];lia.
- intros node off In Offset;change(Ycij lo hi off(theWord(memory t(node+n2w off)%w))(theWord(memory t(node+n2w(off+8))%w))).
assert(Fit:off+16<=YcX(kinds node)).
{ destruct(kinds node);cbn[YTk]in Offset;try discriminate Offset;injection Offset as<-;cbn[YcX];lia. }
rewrite !W by(assumption||lia);exact(Values node off In Offset).
Qed.
End QaWW.
Module QaWX.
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
Import QaNM Qcx Qfw Qcm QaEe QaS Qe2 QaT QaWW QaWU QaWV QnF QQ Qaa QaH QaM QaD QaZ QMc QbJ QJ QU QT QN QaN Qag Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YcmF {F}(s:state 64 F)ws off:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->eval s(YRp(strlit "ws")(n2w off))=Some(ValWord(ws+n2w off)%w).
Proof.
intro W;unfold YRp;cbn[eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Local Lemma YcmG {F}:@YcQW F YP2.
Proof.
change(@YcQW F(Seq(Yl8(strlit "bs")80)YCc)).
apply YcQX;[discriminate|reflexivity|exact YbnL].
Qed.
Local Lemma YcmH:YclT=Store(YRp(strlit "ws")(n2w 32))(Var Local(strlit "t")).
Proof. reflexivity. Qed.
Theorem YcmI {F}(s t:state 64 F)ws a ret:mapped s ->YaK(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a<>(ws+n2w 32)%w ->evaluate(YclU,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M(hp&Hp&Below&Limit)Ws Apart Run.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(args&body&ls&shape&val&z&last&_&L&_&Call&Scalar&_&Tail& ->).
destruct(YfC val Scalar)as(tab& ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
set(bound:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)z))in Tail.
assert(Copy:memory z a=memory s a).
{ exact(YbnB callee z hp _ M Hp Limit Call a Below). }
assert(W:FLOOKUP(globals bound)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws)).
rewrite(Yap(strlit "ws")YTR world_state_unchanged_by_tables(Yh guestFn_htab_new,callee)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Call).
exact Ws. }
assert(Alloc:YaK(w2n a+8)(globals bound)).
{ exact(Y4z callee z(Yh guestFn_htab_new)_(w2n a+8)eq_refl M(ex_intro _ hp(conj Hp(conj Below Limit)))Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(YaE YclT YP2 bound last ret eq_refl Tail)as(u&Store&Rest).
rewrite YcmH in Store.
assert(T:Ya bound(strlit "t")tab)by apply YaT.
destruct(YbS bound u _(Var Local(strlit "t"))_ tab(YcmF bound ws 32 W)T Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&G).
assert(Map:mapped bound)by exact(YI _ _ _ _ Call M).
change(memory last a=memory s a).
rewrite(YcmG u last a ret(YI _ _ _ _ Store Map)ltac:(rewrite G;exact Alloc)Rest),Keep by exact Apart.
exact Copy.
Qed.
Theorem YcmJ {F}(s t:state 64 F) (hp ws root:word 64)floor lo hi kinds live ret:mapped s ->YaK(w2n hp)(globals s) ->YaK(w2n ws+40)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Ya s(strlit "root")root ->w2n ws+40<=floor ->Yj0 s hp lo hi kinds live ->YDE 0 floor kinds live ->evaluate(YcQa,s)=(Some(panSem.Return ret),t) ->memory t(ws+n2w 24)%w=panSem.Word root/\Yj0 t hp lo hi kinds live/\ forall a,YaK(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a.
Proof.
intros M Alloc World Ws Root Low Forest Sep Run.
destruct World as(front&H&Fit&Top).
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)by(intros;apply Yo;pose proof(w2n_lt front);lia).
rewrite witness_cache_initializer_shape in Run.
destruct(YaE(Store(YRp(strlit "ws")(n2w 24))(Var Local(strlit "root")))YclU s t ret eq_refl Run)as(u&Put&Rest).
destruct(YbS s u _(Var Local(strlit "root"))_ root(YcmF s ws 24 Ws)Root Put)as(_&Value&Other).
destruct(Ybl _ _ _ _ Put)as(_&G).
assert(Map:mapped u)by exact(YI _ _ _ _ Put M).
assert(W:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws))by(exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ws"))G)Ws)).
assert(Keep:forall a,YaK(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a).
{ intros a Backed Apart24 Apart32.
rewrite(YcmI u t ws a ret Map ltac:(now rewrite G)W Apart32 Rest).
exact(Other a Apart24). }
split.
- rewrite(YcmI u t ws(ws+n2w 24)%w ret Map).
+exact Value.
+rewrite G;exists front;split;[exact H|rewrite Offsets by lia;lia].
+exact W.
+intro E;apply(f_equal w2n)in E;rewrite !Offsets in E by lia;lia.
+exact Rest.
- split;[|exact Keep].
apply(YcmE s t hp floor lo hi kinds live Forest Sep).
intros a Above Below.
assert(Distinct:forall off,off<40 ->a<>(ws+n2w off)%w).
{ intros off Small ->;rewrite Offsets in Above by exact Small;lia. }
apply Keep;[|exact(Distinct 24 ltac:(lia))|exact(Distinct 32 ltac:(lia))].
destruct Alloc as(top&Ptr&Bound&Ceiling).
exists top;split;[exact Ptr|lia].
Qed.
End QaWX.
Module QaWY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVk QaVl QF3 QaNM QaWX QDY Qfw Qdx QaH Qcm Qbp QaN QJ QaS QnF Qae Qad QQ QN QT QU QaZ Qaa Qdc QaM QMc Qac Qc8 QaD Qas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YcmK:=Yh guestFn_state_init.
Local Definition YcmL off key:prog 64:=Store(YRp(strlit "ws")(n2w off))(loc key).
Local Definition YcmM:=before_mark YcQw YcmK.
Local Lemma YcmN:YcmM=Seq(Yl8(strlit "ws")40) (Seq(YcmL 0 "nodedb")(Seq(YcmL 8 "state_root") (Seq(YcmL 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.
Local Lemma YcmO {F}(s t:state 64 F) (hp a:word 64):mapped s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->evaluate(YcmM,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite YcmN in Run.
destruct(Ya1 _ _ _ _ Run)as(u&Alloc&Tail).
destruct(Ya1 _ _ _ _ Tail)as(v&PutDb&Rest).
destruct(Ya1 _ _ _ _ Rest)as(w&PutHash&Last).
destruct(Ya1 _ _ _ _ Last)as(z&PutCode&End).
rewrite evaluate_eqn in End;injection End as<-.
destruct(Ytl s u(strlit "ws")40 hp(proj1 M)Hp(proj2 Range)eq_refl Alloc)as(Room&Top&Aligned&G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:YaK(w2n a+8)(globals u)).
{ exists(Yac hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(Ybl _ _ _ _ PutDb)as(_&Gv).
destruct(Ybl _ _ _ _ PutHash)as(_&Gw).
pose proof(YI _ _ _ _ Alloc M)as Mu.
pose proof(YI _ _ _ _ PutDb Mu)as Mv.
pose proof(YI _ _ _ _ PutHash Mv)as Mw.
rewrite(YbnH(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(YbnH(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(YbnH(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu H Ws(proj1 Range)(proj2 Range)PutDb).
exact(YbnD Global(strlit "ws")(strlit "alloc")[Const(n2w 40)] (or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.
Theorem YcmP {F}(s t:state 64 F) (hp db hash descriptors:word 64)n lo hi ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->Yqw s db descriptors n lo hi ->evaluate(YcmK,s)=(Some(panSem.Return ret),t) ->exists en last root(post closed:state 64 F),reached YcmK s(Yh guestFn_decode_witness_to_mpt)en/\ Ya en(strlit "db")db/\Ya en(strlit "root_hash")hash/\ Yqw en db descriptors n lo hi/\ evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\ mapped en/\(forall fp sp,YaH s hp fp sp ->YbA hp fp sp ->YaH en(Yac hp(n2w 40))fp sp/\YbA(Yac hp(n2w 40))fp sp) /\ w2n hp+40<=w2n(Yac hp(n2w 40)) /\ FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp) /\memory en hp=panSem.Word db/\ FLOOKUP(locals post)(strlit "root")=Some root/\mapped post/\ memory post=memory last/\globals post=globals last/\ evaluate(YcQa,post)=(Some(panSem.Return ret),closed) /\ memory t=memory closed/\globals t=globals closed.
Proof.
intros M Hp Top Descs Db Hash Owner Run.
change(evaluate(Seq(Yl8(strlit "ws")40) (Seq(YcmL 0 "nodedb")(Seq(YcmL 8 "state_root") (Seq(YcmL 16 "codedb")root_binding))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(Yl8(strlit "ws")40)_ s t ret eq_refl Run)as(x&Alloc&Rest).
destruct(YaE(YcmL 0 "nodedb")_ x t ret eq_refl Rest)as(y&PutDb&Rest').
destruct(YaE(YcmL 8 "state_root")_ y t ret eq_refl Rest')as(z&PutHash&Last).
destruct(YaE(YcmL 16 "codedb")root_binding z t ret eq_refl Last)as(u&PutCode&Body).
assert(At:reached YcmK s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(YcmM,s)=(None,u)).
{ rewrite YcmN.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(YcmO s u hp a M Hp(conj Low Top)Cut). }
pose proof(Y4z s u YcmM None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])Cut(or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom&_&Endian&_).
assert(OwnerU:Yqw u db descriptors n lo hi).
{ apply(Yck9 s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(YckA s u descriptors hp n lo hi Descs(proj2(Yck6 s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(Ybl _ _ _ _ PutCode)),(proj1(Ybl _ _ _ _ PutHash)), (proj1(Ybl _ _ _ _ PutDb)).
exact(Yauj _ _ _ _ _ Alloc). }
assert(DbU:Ya u(strlit "nodedb")db)by(unfold Ya;rewrite Locs;exact Db).
assert(HashU:Ya u(strlit "state_root")hash)by(unfold Ya;rewrite Locs;exact Hash).
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ At Body)as(args&pc&ls&rt&val&last&exit&Args&Look&Visit&Call&_&_&Suffix&Exit).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in*end.
lazymatch type of Suffix with evaluate(_,?entry)=_=>set(post:=entry)in*end.
destruct(Ytl s x(strlit "ws")40 hp(proj1 M)Hp Top eq_refl Alloc)as(Room&Limit&Aligned&G).
assert(Global:globals en=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 40)))) |+ (strlit "ws",ValWord hp)).
{ unfold en;cbn[set_locals dec_clock set_clock globals].
rewrite(proj2(Ybl _ _ _ _ PutCode)), (proj2(Ybl _ _ _ _ PutHash)),(proj2(Ybl _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,YaH s hp fp sp ->YbA hp fp sp ->YaH en(Yac hp(n2w 40))fp sp/\YbA(Yac hp(n2w 40))fp sp).
{ intros fp sp Ptr(Base&_&FpFloor&Between&High&_&FpAligned&SpAligned).
split.
- unfold YaH;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp))by(rewrite Global,FLOOKUP_UPDATE;reflexivity).
assert(Installed:memory en hp=panSem.Word db).
{ assert(Mx:mapped x)by exact(YI _ _ _ _ Alloc M).
assert(My:mapped y)by exact(YI _ _ _ _ PutDb Mx).
assert(Mz:mapped z)by exact(YI _ _ _ _ PutHash My).
assert(Wx:FLOOKUP(globals x)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wy:FLOOKUP(globals y)(strlit "ws")=Some(ValWord hp))by(rewrite(proj2(Ybl _ _ _ _ PutDb));exact Wx).
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord hp))by(rewrite(proj2(Ybl _ _ _ _ PutHash));exact Wy).
assert(Dx:Ya x(strlit "nodedb")db)by(unfold Ya;rewrite(Yauj _ _ _ _ _ Alloc);exact Db).
pose proof(YcmF x hp 0 Wx)as Addr.
rewrite(proj1 WORD_ADD_0)in Addr.
destruct(YbS x y _(loc "nodedb")_ db Addr Dx PutDb)as(_&Pointer&_).
assert(Offsets:forall off,off<=16 ->w2n(hp+n2w off)%w=w2n hp+off)by(intros;apply Yo;pose proof(w2n_lt(Yac hp(n2w 40)));lia).
change(memory u hp=panSem.Word db).
rewrite(YsW z u _ _ _(w2n hp+1)Mz(YcmF z hp 16 Wz)ltac:(rewrite Offsets by lia;lia)PutCode hp ltac:(lia)).
rewrite(YsW y z _ _ _(w2n hp+1)My(YcmF y hp 8 Wy)ltac:(rewrite Offsets by lia;lia)PutHash hp ltac:(lia)).
exact Pointer. }
assert(LocalRoot:FLOOKUP(locals post)(strlit "root")=Some val)by(unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapPost:mapped post)by exact(YI _ _ _ _ Call Map).
exists en,last,val,post,exit.
split;[exact Visit|split;[reflexivity|split;[reflexivity|split]]].
- destruct OwnerU as(keys&nodes&order&cap&Index&Count&Extent&Layout).
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj Extent Layout))).
- split;[exact Call|split;[exact Map|split;[exact Arenas|]]].
split;[exact Room|split;[exact Ws|split;[exact Installed|split;[exact LocalRoot|split;[exact MapPost|]]]]].
split;[reflexivity|split;[reflexivity|split;[exact Suffix|]]].
exact(conj(f_equal(@memory _ _)Exit)(f_equal(@globals _ _)Exit)).
Qed.
End QaWY.
Module QaWZ.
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
Import Qad QT QaN Qak QU Qax QfB QaP Qbb.
Local Opaque evaluate Yi.
Import QEX Qd6 QaB.
Lemma YRQ {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcU s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
Qed.
Lemma YcmQ {F} (s t:state 64 F)key size tail hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->key<>strlit "mark" ->size<dimword 64 ->evaluate(YbIh key size tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),reached(YbIh key size tail)s tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\ code u=Yi/\Ya u(strlit "mark")hp/\Ya u key hp/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w size))) /\ w2n hp+size<=w2n(Yac hp(n2w size)) /\w2n(Yac hp(n2w size))<=w2n Yy/\ (forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ globals t=globals last/\memory t=memory last/\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(YRQ _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&_&Mark&R0&E0& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe L0)as ->.
destruct(Ymd(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(YRQ _ _ _ _ _ _ _ _ _ _ R0 E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&_&Allocate&R1&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yex in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w size))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact R1|];split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)|]].
unfold Ya,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8(split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
End QaWZ.
Module QaWa.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVT QaVQ QbJ QJ QaN Qab QrI QrZ Q0y QU QN QT QaD QaWZ Qa0y QtE Qas QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition YcmR:=Yh guestFn__decode_witness_node.
Definition YcmS:prog 64:=match witness_root_body with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q))))=>q|_=>Skip end.
Local Lemma YcmT {F}(s t:state 64 F)g tail v:v<>ValWord(n2w 0) ->evaluate(Seq(If g(panLang.Return(Const(n2w 0)))panLang.Skip)tail,s)= (Some(panSem.Return v),t) ->evaluate(If g(panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,s) /\ evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros Nonzero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run|-*;cbn[evaluate_body]in Run|-*.
destruct(eval s g)as[[[test]| |]|];try discriminate Run.
destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[injection Run as Eq _;congruence|discriminate Run].
- rewrite(evaluate_eqn panLang.Skip)in Run|-*;auto.
Qed.
Local Example decode_root_lookup_names:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)], (Yh guestFn_memeq,One)) /\ FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)], (Yh guestFn_nodedb_lookup,Comb[One;One;One])) /\ FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(YcmR,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcmU {F}(s t:state 64 F)db hash arr count lo hi ret:code s=Yi ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->Yciw s db arr count lo hi ->evaluate(witness_root_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->exists en final p n child(post closed:state 64 F),reached witness_root_body s YcmR en/\ Ya en(strlit "db")db/\Ya en(strlit "p")p/\Ya en(strlit "n")n/\ lo<=w2n p/\w2n p+w2n n<=hi/\ evaluate(YcmR,en)=(Some(panSem.Return child),final) /\ (forall hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->QtE.framed s en hp fp sp) /\ FLOOKUP(locals post)(strlit "nd")=Some child/\Ya post(strlit "root_hash")hash/\ code post=Yi/\memory post=memory final/\globals post=globals final/\ evaluate(YcmS,post)=(Some(panSem.Return ret),closed) /\ memory t=memory closed/\globals t=globals closed.
Proof.
intros C DB H Owned Run Nonzero.
destruct(decode_root_lookup_names)as(EqualDecl&LookupDecl&DecodeDecl).
destruct(YRQ _ _ _ _ _ _ _ _ _ _(reached_root witness_root_body s)Run)as(args&body&ls&shape&eq&compared&last&_&Found&_&Compare&AtComp&Rest&ExitCompare).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_&&_)%bool;[injection Found as<- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_=>pose proof(Y0T st compared _ C Compare)as Frame end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(comp:=st)in*end.
assert(Ccomp:code comp=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct(YcmT comp last _ _ _ Nonzero Rest)as(Skip&Query).
assert(DbComp:Ya comp(strlit "db")db)by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:Ya comp(strlit "root_hash")hash)by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
lazymatch type of Rest with evaluate(Seq ?a ?b,_)=_=>pose proof(reached_child _ _ _ _ _ _ AtComp(seq_right_run a b comp comp Skip))as AtQuery end.
destruct(YRQ _ _ _ _ _ _ _ _ _ _ AtQuery Query)as(vs&qb&qls&qsh&result&found&final&Args&Look&_&Read&AtNear&Tail&ExitQuery).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as<-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ycj1 entry found result Read)as[Miss|(vp&vn&Hit)].
{ subst result.
lazymatch type of Tail with evaluate(Seq(If ?g ?ok _)_,?st)=_=>set(at_guard:=st)in*;assert(Yes:eval at_guard g=Some(ValWord(n2w 1)))by(unfold at_guard;cbn[eval set_var set_locals locals Y0C];rewrite FLOOKUP_UPDATE;reflexivity);rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Yes in Tail;destruct(evaluate(ok,at_guard))as[[out|]done]eqn:Fail end.
all:assert(Cguard:code at_guard=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
- injection Tail as CodeFail _;subst out;exfalso;exact(Y71 _ _ _ _ Cguard Fail I).
- exfalso;exact(Y71 _ _ _ _ Cguard Fail I). }
subst result.
lazymatch type of Tail with evaluate(_,?st)=_=>set(near_decode:=st)in*end.
assert(Cnear:code near_decode=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
lazymatch type of Tail with evaluate(Seq(If ?g ?ok panLang.Skip) ?q,near_decode)=_=>destruct(YaE(If g ok panLang.Skip)q near_decode final ret eq_refl Tail)as(guarded&Guard&Decode);pose proof(YIu g _ near_decode guarded Cnear Guard)as Same;subst guarded;pose proof(reached_child _ _ _ _ _ _ AtNear(seq_right_run(If g ok panLang.Skip)q near_decode near_decode Guard))as DecoderCall end.
destruct(YRQ _ _ _ _ _ _ _ _ _ _ DecoderCall Decode)as(vs&dbd&dls&dsh&child&decoded&wrapper_tail&DArgs&DLook&AtDecode&DRun&_&After&ExitDecode).
assert(R:FLOOKUP(locals near_decode)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))by(unfold near_decode;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(DbNear:Ya near_decode(strlit "db")db)by(unfold near_decode,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DbComp).
cbn[extra.OPT_MMAP eval]in DArgs;rewrite DbNear,R in DArgs;injection DArgs as<-.
unfold lookup_code in DLook;rewrite Cnear,DecodeDecl in DLook.
destruct(_&&_)%bool eqn:Shape in DLook;[injection DLook as<- <- <-|discriminate DLook].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
assert(Shapes:shape_of vp=One/\shape_of vn=One).
{ inversion Shape as[|a b xs ys _ Next];subst.
inversion Next as[|c d cs ds P Last];subst.
inversion Last as[|e h es hs N _];split;symmetry;assumption. }
destruct(YfC vp(proj1 Shapes))as(p& ->).
destruct(YfC vn(proj2 Shapes))as(n& ->).
assert(Rows:Yciw entry db arr count lo hi).
{ change(Yciw(Yl entry)db arr count lo hi).
change(Yl compared=Yl s)in Frame.
change(Yciw(Yl compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(Yciy entry found db hash arr count lo hi p n Ccomp eq_refl eq_refl Rows Read)as(_&_&_&Bounds).
lazymatch type of DRun with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of After with evaluate(_,?st)=_=>set(post:=st)in*end.
assert(Orig:Yl entry=Yl s)by(change(Yl compared=Yl s);exact Frame).
assert(EntryFrame:forall hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->QtE.framed s en hp fp sp).
{ intros hp fp sp Map Arena Order.
pose proof(f_equal(@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal(@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal(@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal(@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:QtE.framed s entry hp fp sp).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold YaH;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(YaFl _ _ _ _ LookupFrame s entry found hp fp sp _ E Read). }
assert(HashPost:Ya post(strlit "root_hash")hash).
{ unfold post,near_decode,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hcomp. }
assert(NodePost:FLOOKUP(locals post)(strlit "nd")=Some child).
{ unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cpost:code post=Yi).
{ unfold post;cbn[set_var set_locals code].
rewrite(evaluate_code_invariant _ _ _ _ DRun);exact Cnear. }
assert(Mem:memory t=memory wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
assert(Glob:globals t=globals wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
exists en,decoded,p,n,child,post,wrapper_tail;split;[exact AtDecode|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
split;[tauto|split;[tauto|split;[exact DRun|split;[exact EntryFrame|]]]].
exact(conj NodePost(conj HashPost(conj Cpost(conj eq_refl(conj eq_refl(conj After(conj Mem Glob))))))).
Qed.
End QaWa.
Module QaWb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaWQ QaWS QaWN QxW QaWR Qa77 Qa76 Qa1B Qa1A Qa17 Q8U Qas Qad Qa6 QaWT QaWV QaWK QaP QwY Qqd QyZ Qp9 QaWU QQ Qae QT QU.
Open Scope N_scope.
Definition YcmV {F}(s:state 64 F) (hp:word 64)lo hi kinds live out:Prop:= (exists node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\YfG live node) \/ (exists frame record arr,out=YtD record/\ (frame=ExtensionFrame \/frame=BranchFrame 0) /\ w2n arr+16*YXA frame<=w2n hp/\ Ycly s record arr(YXA frame)lo hi/\ Ycm2 s kinds live record frame/\YI5(memory s)record frame/\ YDE(w2n arr)(w2n arr+16*YXA frame)kinds live).
Local Lemma trie_blocks_raise hp upper kinds live:hp<=upper ->Yjl hp live kinds ->Yjl upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:Yjl(w2n hp)live kinds ->w2n hp<=w2n base ->forall node,live node ->(live node \/node=base) /\Yf4 kinds base kind node=kinds node.
Proof.
intros(Fit&_)Grow n In;split;[left;exact In|].
unfold Yf4;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[YcX]in Fit;lia.
Qed.
Theorem YcmW {F}(s t:state 64 F) (hp fp sp input size:word 64)lo hi kinds live out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->Yj0 s hp lo hi kinds live ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->exists next ks more,Yn t next/\w2n hp<=w2n next/\ Yj0 t next lo hi ks more/\ (forall n,live n ->more n/\ks n=kinds n) /\ Ycm7(w2n hp)live more/\ YcmV t next lo hi ks more out.
Proof.
intros M Arena Order P N Low High Upper(Layout&Graph&Values)Run.
pose proof(Yb7B s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(Y8i _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(Y8j _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(Yclw s t hp fp sp input size lo hi out M Arena Order P N Low High Upper Run)as[(Empty&End)|(count&entry&final&Map&Pointers&ArenaOrder&Size&Arr&Rows&Pe&Ne&Mem&G&Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
left;exists(n2w 0);split;[exact Empty|left;reflexivity]. }
destruct Case as[(-> &Pair)|(-> &Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yac hp(n2w 32))in*.
destruct(Yb78 entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)as(arm&end_arm&base&path&plen&flag&MappedArm&PtrArm&OrderArm&GrowArm&OldCells&A&Ps&Ns&Compact&GArm&MArm&Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(Yclx entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(YaH5 arm end_arm out Arm)as[Leaf|Extension].
+destruct(Ycll arm end_arm base fp sp hp path plen flag input size lo hi out MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)as(ptr&len&Answer&Value&Length&L&H&Tag).
destruct(YaH7 arm end_arm base fp sp path plen flag input size out MappedArm PtrArm OrderArm Compact Ps Ns Leaf)as(_&Room&Next&_&_).
set(next:=Yac base(n2w 64))in*.
set(ks:=Yf4 kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(YcmB(memory t)(memory t)base(w2n next)lo hi kinds live leaf_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem,MArm;exact Tag)Logic.I(Ycld(memory t)base lo hi ptr len ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))as(New&NewGraph&NewValue).
exists next,ks,more;split;[unfold Yn;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
left;exists base;split;[exact Answer|right;right;reflexivity].
+destruct(Ycm1 arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(record&Answer&Record&_).
destruct(YaHR arm end_arm base fp sp(n2w 0)[]hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)as((fresh&Ret&_&_&_&End&_&Fields&_) &_).
rewrite Answer in Ret;unfold YtD in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold Yn;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
*unfold Ycly,Ysv,descriptor in*;rewrite Mem,MArm;exact Record.
*split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yac hp(n2w 272))in*.
change(w2n hp+272<=w2n base)in Size.
destruct(Ycm0 entry final base fp sp hp input size lo hi out Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record&Answer&Record&Link&Tag&Zeros).
destruct(YaHO entry final base fp sp(n2w 0)[]hp input size out Map Pointers ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh&Ret&_&_&_&End&_&Fields&_) &_).
rewrite Answer in Ret;unfold YtD in Ret;injection Ret as Match;subst fresh.
set(next:=Yac base(n2w 176))in*.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(YaHU base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:YDD(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold YkV,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(YcmB(memory t)(memory t)base(w2n next)lo hi kinds live branch_block(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)ltac:(rewrite Mem;exact Tag)NextEdges(Ycle _ _ _ _ Zero))as(New&NewGraph&NewValue).
exists next,(Yf4 kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold Yn;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+unfold Ycly,Ysv,descriptor in*;rewrite Mem;exact Record.
+split.
*exists base;split;[right;reflexivity|split;[unfold Yf4;destruct(decide _);congruence|rewrite Mem;exact Link]].
*split;[rewrite Mem;exact Fields|].
intros q[Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End QaWb.
Module QaWc.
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
Import Parameters.
Import QaWb Qa1D Qa6x Qa1C Qa6 Qa0X QaWT QaWS Qa1J Qgn Q8U Qa0Z Qas Qa77 Qa19 QaWV QaWK QaP QyZ Qp9 QaVk QaVl Qae Qaa QT QQ QN QU QaB QaZ Qa73 QaWR Qbc QaH QaM QbB QaWU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma decode_arm_shape:YaHd=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step") [Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame(m:Yxe)q f g:YI5 m q f ->YI5 m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YI5];try reflexivity.
- intros A(_&B&_);rewrite A in B;discriminate B.
- intros(_&A&_)B;rewrite A in B;discriminate B.
- intros(I&_&A) (J&_&B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:name<>Ybv ->name<>strlit "slot" ->name<>YeK ->FLOOKUP(locals s)(strlit "d")=Some(YtD q) ->YI5(memory s)q frame ->w2n q+88<=dimword 64 ->Ya s Ybv top ->Ya s name w ->evaluate(YaAE,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya1 _ _ _ _ Run)as(u&Link&More).
destruct(Ya1 _ _ _ _ More)as(v&PutTop&More').
destruct(Ya1 _ _ _ _ More')as(z&Select&PutMode).
destruct(Ybl _ _ _ _ Link)as(L&_).
destruct(YcZ _ _ _ _ PutTop)as(value&Value& ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as<-.
set(entry:=set_var Ybv(ValWord q)u)in*.
assert(T:Ya entry Ybv q)by apply YaT.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op Add[YaAD;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAD eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbS s u _(Var Local Ybv)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
assert(Fields':YI5(memory entry)q frame).
{ destruct frame;cbn[YI5]in*;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(YaAH entry z q frame T Fields' Select)in PutMode.
destruct(YcZ _ _ _ _ PutMode)as(value&_& ->).
apply(Yat _ YeK value name w ltac:(congruence)).
apply(Yat _(strlit "slot") (ValWord(YaAG frame))name w ltac:(congruence)).
unfold entry;apply(Yat _ Ybv(ValWord q)name w ltac:(congruence)).
unfold Ya in*;rewrite L;exact W.
Qed.
Theorem YcmX {F}(s t:state 64 F) (hp fp sp db originals top input size:word 64)n lo hi frames kinds live:Ysa s hp fp sp top frames 1 ->Yqw s db originals n lo hi ->w2n originals+16*n<=w2n hp ->active_witness_records s hp lo hi kinds live top frames ->separated_record_arrays(memory s)top frames kinds live ->Yj0 s hp lo hi kinds live ->Ya s(strlit "db")db ->Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists next scratch top' frames' mode ks more,w2n hp<=w2n next/\Ysa t next fp scratch top' frames' mode/\ Yqw t db originals n lo hi/\ active_witness_records t next lo hi ks more top' frames' /\ separated_record_arrays(memory t)top' frames' ks more/\ Yj0 t next lo hi ks more/\ Ycm7(w2n hp)live more/\YNy s t hp/\ (forall n0,live n0 ->ks n0=kinds n0) /\ (forall k w,k<>Ybv ->k<>YeK ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) /\ ((mode=0/\exists child,Ya t(strlit "result")child/\YfG more child) \/ (mode=2/\exists f,frames'=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAG f))).
Proof.
intros(M&Ptrs&Order&Top&Mode&Chain&Owners&_)Owned Size Rows Separated Forest Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaHe s Mode),decode_arm_shape in Run.
destruct(Yhl _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&L&Call&Tail&Exit).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)as(next&Grow&Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as<-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY|+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input) |+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)by(exact(Yb7B callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(YcmW callee z hp fp sp input size lo hi kinds live val M Ptrs Order P N Low High Cap Forest Call)as(forest_heap&ks&more&Heap&_& (Blocks&Graph&Values) &Extends&NewAbove&Fields).
destruct(Yb6s s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)as(ScratchKeep&_).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(Ycm5 top frames(memory s)(w2n sp)scratchEnd a Chain ltac:(vm_compute;discriminate)A);lia. }
assert(Map:mapped t)by exact(YI _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->Ya s k w ->Ya entry k w).
{ intros k w Diff W;unfold entry;apply Yat;[congruence|exact W]. }
assert(T:Ya entry Ybv top)by exact(EntryWord Ybv top ltac:(discriminate)Top).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply Ycw;[congruence|exact W]. }
match goal with|- ?goal=>assert(Finish:forall scratch new_top new_frames mode,YaH t next fp scratch ->YbA next fp scratch ->Yn z next ->witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->branch_owners(memory t)new_top new_frames(w2n next) ->Ya t Ybv new_top ->Ya t YeK(n2w mode) ->YaHx t next new_frames mode -> (forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->active_witness_records t next lo hi ks more top frames/\ separated_record_arrays(memory t)top frames ks more/\ (active_witness_records t next lo hi ks more new_top new_frames ->separated_record_arrays(memory t)new_top new_frames ks more -> (forall k w,k<>Ybv ->k<>YeK ->k<>strlit "result" ->k<>strlit "slot" ->Ya s k w ->Ya t k w) -> ((mode=0/\exists child,Ya t(strlit "result")child/\YfG more child) \/ (mode=2/\exists f,new_frames=f::frames/\ (f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaAG f))) ->goal))end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(Ycm3 s t hp next lo hi kinds live ks more top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(YcmA s t hp lo hi kinds live ks more top frames Rows Separated NewAbove(fun n0 H=>proj2(Extends n0 H))KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(Yck9 s t db originals n lo hi hp Owned(proj1 Ptrs)_ Dom Endian _ _).
+exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+intros a _ Fits;exact(Old a Fits).
+refine(YckA s t originals hp n lo hi Size(proj2(Yck6 s db originals n lo hi Owned))_).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
exact(conj Blocks(conj(Y8i _ _ next _ _ Blocks Graph Keep) (Y8j _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with|- ?goal=>assert(ReturnChild:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z)(w2n sp)scratchEnd top frames ->branch_owners(memory z)top frames(w2n next) ->goal)end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(YaHf entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:YaH t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:Ya t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeK(ValWord(n2w 0)) (strlit "result")child ltac:(discriminate));apply YaT. }
assert(Result:YfG more child).
{ destruct Fields as[(child' &Ans&In)|(f&rec&arr&Ans&_)];rewrite Answer in Ans;[injection Ans as<-;exact In|unfold YtD in Ans;discriminate Ans]. }
assert(Top':Ya t Ybv top).
{ apply Leave;[discriminate|rewrite U].
apply(Yat _ YeK(ValWord(n2w 0))Ybv top ltac:(discriminate)).
apply(Yat _(strlit "result") (ValWord child)Ybv top ltac:(discriminate));exact T. }
assert(Mode':Ya t YeK(n2w 0))by(apply Leave;[discriminate|rewrite U;apply YaT]).
destruct(Finish sp top frames 0 End Ord(proj1 Arena)ltac:(rewrite Mem;exact Ch)ltac:(rewrite Mem;exact Own)Top' Mode' ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal(fun m=>m a)Mem))as(Active&Sep&Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold Ya,YcU,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(Yat _ YeK(ValWord(n2w 0))k w ltac:(congruence)).
apply(Yat _(strlit "result") (ValWord child)k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V&Arena&Ord&Ch&Own)| [(child&V&Fit&Arena&Ord&Ch&Own)|(f& (q&V&NZ&Floor&Room&Arena&Ord&PhysicalFields&Ch) &Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child&Ans&_)|(frame&record&arr&Ans&Fresh&Extent&Desc&Branch&Frame&SepNew)].
{ rewrite V in Ans;unfold YtD in Ans;discriminate Ans. }
rewrite V in Ans;unfold YtD in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame(memory z)q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record&Ans&Own&OldOwn).
rewrite V in Ans;unfold YtD in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold Yn in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_&_&_&_&B&_);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaAI entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)as(Ch' &Top' &Mode' &Slot&G&_).
pose proof(YaHK entry u(ValWord(n2w 1))q top(w2n sp)scratchEnd frames f(w2n next)D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)as Own'.
destruct(Yb6r entry u(ValWord(n2w 1))q top D T Install)as(Link&Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_&B&A&C&_);lia. }
assert(End:YaH t next fp q).
{ rewrite Exit;change(YaH u next fp q);unfold YaH;rewrite G;exact Arena. }
assert(TopFinal:Ya t Ybv q)by exact(Leave Ybv q ltac:(discriminate)Top').
assert(MdFinal:Ya t YeK(n2w 2))by exact(Leave YeK(n2w 2)ltac:(discriminate)Mode').
assert(SlotFinal:Ya t(strlit "slot")(YaAG f))by exact(Leave(strlit "slot") (YaAG f)ltac:(discriminate)Slot).
destruct(Finish q q(f::frames)2 End Ord(proj1 Arena)ltac:(rewrite Exit;exact Ch')ltac:(rewrite Exit;exact Own')TopFinal MdFinal ltac:(left;split;[reflexivity|discriminate])KeepNew)as(Old&SepOld&Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia. }
apply Finish'.
+change(exists a prev,w2n a+16*YXA f<=w2n next/\ Ycly t q a(YXA f)lo hi/\ Ycm2 t ks more q f/\memory t q=panSem.Word prev/\ active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
*destruct Desc as(A&B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
-- exact(Yclx z t arr(YXA f)next lo hi KeepNew Extent B).
*split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br&In&K&Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+exists arr,top;split.
*rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
*split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
*rewrite Exit;unfold Ya,YcU,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
*apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields ltac:(pose proof(w2n_lt sp);lia)T(EntryWord k w Diff W)Install).
+right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
End QaWc.
Module QaWd.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qas Qax Qa1 QrZ Qa11 QtE Qa0a Qa0x QaVT QaVQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcmY(ptr len hash:word 64):panSem.v 64:=panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].
Local Example reference_database_lookup:FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)], (Yh guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem YcmZ {F}(s t:state 64 F)hp fp sp db arr count lo hi input size ptr len hash:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->lo<=w2n input ->w2n input+w2n size<=hi -> (forall en,framed s en hp fp sp ->Yciw en db arr count lo hi) ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(YcmY ptr len hash)),t) ->lo<=w2n ptr/\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&u&_&Prefix& ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaG6 _ _ _ _ start u _(proj1 M)Prefix)as(args&pc&ls&rt&item&z&_&Look&Read&Rest).
set(entry:=set_locals ls(dec_clock start))in*.
assert(Pre:framed s entry hp fp sp)by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(YYk _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(YaFe _ _ _ _ entry z item Look(proj1 M)Read)as(tag&key&keylen&total& ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y6f in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y8x _ _ _ _ parsed _ _ Inline)as(a&b&c&d&_&B&C&_&Val&_).
unfold YcmY in Val;injection Val as _ BP CN _.
assert(Pt:Ya parsed(strlit "p")input)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply Y6f in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y8x _ _ _ _ _ _ _ Empty)as(a&b&c&d& [= <-] &_&_&_&Val&_);discriminate Val. }
assert(Code:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(Ybd _ _ _ _ _ _ _ _ DBCall)as(vs&body&db_ls&db_sh&ret&looked&final&Args&DbLook&DbRun&Tail& ->).
assert(DbP:Ya parsed(strlit "db")db)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as<-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_&&_)%bool;[injection DbLook as<- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st)in*end.
destruct(Ycj1 db_entry looked ret DbRun)as[Miss|(vp&vn&Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,?st)=_=>set(current:=st)in*;assert(Guard:eval current g=Some(ValWord(n2w 1)))by(unfold current;cbn[eval set_var set_locals locals Y0C];rewrite FLOOKUP_UPDATE;reflexivity)end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun end.
2:{ exfalso;eapply Y9E;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(Ybd _ _ _ _ _ _ _ _ MissRun)as(As&f&Ls&Rt&n&a&b&_&_&_&End&_).
destruct(Y8x _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_);discriminate Val. }
subst ret.
apply Y6f in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ybd _ _ _ _ _ _ _ _ Missing)as(As&f&Ls&Rt&n&a&b&_&_&_&End&_).
destruct(Y8x _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_);discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in*end.
destruct(Y8x _ _ _ _ current _ _ Found)as(a&b&c&d&_&B' &C' &_&Val&_).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as<-;injection C' as<-.
unfold YcmY in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(Yciy db_entry looked db key arr count lo hi ptr len Code eq_refl eq_refl(Owned _ Keep)DbRun)as(_&_&_&Span).
exact Span.
Qed.
End QaWd.
Module QaWe.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QaVk QaVl QtE Qad Qae QaS.
Open Scope N_scope.
Theorem Ycma {F}(orig en:state 64 F) (hp fp sp db arr:word 64)n lo hi:Yn orig hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->Yqw orig db arr n lo hi ->QtE.framed orig en hp fp sp ->Yqw en db arr n lo hi.
Proof.
intros Hp Top Size Owner(_&Order&Pointers& (Dom&Endian&Kept) &_).
destruct Order as(_&Bound&Below&_).
assert(Floor:YaK(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(Yck9 orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(YckA orig en arr hp n lo hi Size(proj2(Yck6 orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End QaWe.
Module QaWf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWS Qa18 Qa0n Qgn QxW QaWd QaWe QaVk Qas Qad QQ QN QT QU Qbc Qdc QZ Qc8 QaB QhI Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition Ycmb:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition Ycmc:=Op Add[loc "arr";Ycmb].
Local Definition Ycmd:=Op Add[loc "arr";Ycmb;Const(n2w 8)].
Local Definition Ycme:=[loc "db";panLang.Load One Ycmc;panLang.Load One Ycmd].
Local Definition Ycmf:=DecCall(strlit "r")(Comb[One;One;One;One]) (strlit "_resolve_step")Ycme YaCd.
Local Lemma Ycmg:YaH8=Dec(strlit "arr")One(panLang.Load One(increment Ybv(n2w 24)))Ycmf.
Proof. reflexivity. Qed.
Local Lemma Ycmh {F}(s:state 64 F)arr j:Ya s(strlit "arr")arr ->Ya s(strlit "slot")(n2w j) ->eval s Ycmc=Some(ValWord(Yn3 arr(n2w j))) /\ eval s Ycmd=Some(ValWord(Yn3 arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold Ycmc,Ycmd,Ycmb.
cbn[loc eval extra.OPT_MMAP];rewrite !A,!J;unfold Yn3,YgW.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\ Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.
Theorem Ycmi {F}(s t:state 64 F) (hp fp sp db originals record descriptors:word 64)n dcount j lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->w2n originals+16*n<=w2n hp ->Yqw s db originals n lo hi ->Ycly s record descriptors dcount lo hi ->j<dcount ->Ya s Ybv record ->Ya s(strlit "slot")(n2w j) ->Ya s(strlit "db")db ->evaluate(YaH8,s)=(None,t) ->exists(en mid finish:state 64 F)value input size,Yl en=Yl s/\Ya en(strlit "db")db/\ t=YcU s(YcU(set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\ lo<=w2n input/\w2n input+w2n size<=hi/\ Ya en(strlit "p")input/\Ya en(strlit "n")size/\ evaluate(Yh guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\ evaluate(YaCd,set_var(strlit "r")value(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\ (forall ptr len hash,value=YcmY ptr len hash ->lo<=w2n ptr/\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner(Descriptor&Rows)Index TopLocal Slot Db Run.
rewrite Ycmg in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
destruct(Yhi _ _ _ Read)as(a& ->).
pose proof(Ym0 _ _ _ _(Ybh _ _ _ _ TopLocal)Read)as Cell.
rewrite Descriptor in Cell;injection Cell as<-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in*.
change(evaluate(Ycmf,entry)=(None,u))in Body.
destruct(Yhl _ _ _ _ _ _ _ Body)as(args&pc&ls&rt&value&mid&finish&Args&Look&Call&Tail& ->).
assert(DbE:Ya entry(strlit "db")db)by(apply Yat;[discriminate|exact Db]).
assert(SlotE:Ya entry(strlit "slot")(n2w j))by(apply Yat;[discriminate|exact Slot]).
destruct(Ycmh entry descriptors j(YaT _ _ _)SlotE)as(A&B).
cbn[Ycme extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One Ycmc))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One Ycmd))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(Yhi _ _ _ X)as(input& ->).
destruct(Yhi _ _ _ Y)as(size& ->).
injection Args as<-.
pose proof(Ym0 _ _ _ _ A X)as PX.
pose proof(Ym0 _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q&n0&Old&Span).
destruct Old as(OldP&OldN).
change(memory s(Yn3 descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(Yn3 descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP Yi(strlit "_resolve_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)], (Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look; [injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in*end.
destruct Span as(L&_&H).
exists callee,mid,finish,value,input,size.
do 3(split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(YcmZ callee mid hp fp sp db originals n lo hi input size ptr len hash M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(Yck6 en db originals n lo hi).
exact(Ycma callee en hp fp sp db originals n lo hi(proj1 Arena)Top OldSize Owner Framed).
Qed.
End QaWf.
Module QaWg.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QaVS QT Qc8 QaVQ.
Open Scope N_scope.
Local Definition Ycmj:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition Ycmk:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition Ycml:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition Ycmm:exp 64:=panLang.RStruct[Const(n2w 1);Ycmk;Ycml].
Theorem Ycmn {F}(s t:state 64 F)out:evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->out=Y0C(n2w 0)(n2w 0)(n2w 0) \/exists p n,out=Y0C(n2w 1)p n.
Proof.
intro Run.
destruct(Yciv(Yh guestFn_nodedb_lookup)s t out eq_refl Run)as(e&entry&In&_&Return).
change(List.In e[Ycmj;Ycmm])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as<-;reflexivity.
- right;unfold Ycmm in Return;cbn[eval extra.OPT_MMAP]in Return.
destruct(eval entry Ycmk)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry Ycml)as[b|]eqn:B in Return;[|discriminate Return].
destruct(Yhi _ _ _ A)as(p& ->).
destruct(Yhi _ _ _ B)as(n& ->).
exists p,n;injection Return as<-;reflexivity.
Qed.
End QaWg.
Module QaWh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWg QrZ Qa11 Qa1 Qax QT QN QU Qdc Qa0a.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma Ycmo {F}(s t entry:state 64 F)answer:evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->FLOOKUP(locals entry)(strlit "r")=Some answer ->exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\ eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(Ycmn s t answer Run)as[->|(p&n& ->)].
- exists(n2w 0),(n2w 0);cbn[eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn[eval loc];rewrite Binding;split;reflexivity.
Qed.
Theorem Ycmp {F}(s t:state 64 F)input size(p n:panSem.v 64)hash:code s=Yi ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->evaluate(Yh guestFn__resolve_step,s)= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->exists ptr len,p=ValWord ptr/\n=ValWord len.
Proof.
intros C P N Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it&v&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err&u&_&Prefix& ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaG6 _ _ _ _ start u _ C Prefix)as(args&pc&ls&rt&item&z&_&Look&Read&Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in*end.
apply Y6f in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y8x _ _ _ _ parsed _ _ Inline)as(a&b&c&d&_&B&L&_&Val&_).
assert(Pt:Ya parsed(strlit "p")input)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as<-;injection L as<-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply Y6f in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y8x _ _ _ _ _ _ _ Empty)as(a&b&c&d& [= <-] &_&_&_&Value&_).
discriminate Value. }
assert(Code:code parsed=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(Ybd _ _ _ _ _ _ _ _ DbCall)as(vs&body&db_ls&db_sh&answer&looked&final&_&DbLook&DbRun&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "nodedb_lookup")=Some([(strlit "db",One);(strlit "hash",One)],(Yh guestFn_nodedb_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_&&_)%bool in DbLook;[injection DbLook as<- <- <-|discriminate DbLook].
apply Y6f in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ybd _ _ _ _ _ _ _ _ Missing)as(As&f&Ls&Rt&n0&a&b&_&_&_&End&_).
destruct(Y8x _ _ _ _ _ _ _ End)as(x&y&w&zz& [= <-] &_&_&_&Val&_).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in*end.
destruct(Y8x _ _ _ _ current _ _ Found)as(a&b&c&d&_&B&L&_&Val&_).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ycmo _ _ current answer DbRun Binding)as(ptr&len&R&W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as<-;injection L as<-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
Qed.
End QaWh.
Module QaWi.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaWf QaWh QaWV Qa78 Qa11 Qa18 Qa0n QaWT QaVk QaVl Qgn Q8U Qa0X Qas Qad QQ QaP QyZ Qp9 QaWK QN QT QU Qaa QaB Qab Qa73 QaWU QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycmq(frame:witness_frame):N:=match frame with ExtensionFrame=>1|BranchFrame i=>i end.
Definition Ycmr {F}(s:state 64 F)lo hi live descends:=if descends:bool then exists p n,Ya s(strlit "cur_p")p/\Ya s(strlit "cur_n")n/\ lo<=w2n p/\w2n p+w2n n<=hi else exists child,Ya s(strlit "result")child/\YfG live child.
Theorem Ycms {F}(s t:state 64 F) (hp fp sp db originals top:word 64)n lo hi frame rest kinds live:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yqw s db originals n lo hi ->w2n originals+16*n<=w2n hp ->witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->active_witness_records s hp lo hi kinds live top(frame::rest) ->separated_record_arrays(memory s)top(frame::rest)kinds live ->Yj0 s hp lo hi kinds live ->Ya s Ybv top ->Ya s YeK(n2w 2) ->Ya s(strlit "db")db ->Ya s(strlit "slot")(n2w(Ycmq frame)) ->evaluate(snd Yis,s)=(None,t) ->exists next ks more descends,w2n hp<=w2n next/\ YaH t next fp sp/\YbA next fp sp/\ Ya t Ybv top/\Ya t YeK(n2w(YaCe descends)) /\ witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\ active_witness_records t next lo hi ks more top(frame::rest) /\ separated_record_arrays(memory t)top(frame::rest)ks more/\ Yqw t db originals n lo hi/\ Yj0 t next lo hi ks more/\Ycmr t lo hi more descends/\ Ycm7(w2n hp)live more/\YNy s t hp/\(forall n0,live n0 ->ks n0=kinds n0) /\ Ya t(strlit "db")db/\(forall v,Ya s go_key v ->Ya t go_key v).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YaH9 s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yy)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array&prev&_&Descriptor&_&_&_).
assert(Small:Ycmq frame<YXA frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_&_&_& (Fits&_) &_);cbn;lia. }
destruct(Ycmi s t hp fp sp db originals top rec_array n(YXA frame)(Ycmq frame)lo hi M Arena Order HpRange DbSize Db Descriptor Small Top Slot DbLocal Run)as(callee&mid&finish&value&input&size&Layout&DbC&Exit&InL&InH&P&N&Call&Tail&Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in*.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in*.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaH callee hp fp sp)by(unfold YaH;rewrite G;exact Arena).
destruct(YaGA callee mid hp fp sp value Map Ptrs Order Call)as(next&Grow&NextOrder&Next&High&Choice).
assert(T:Ya enter Ybv top)by(unfold Ya,enter,before,Ybv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YFL _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite<-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(YaHC enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_&Low&End&_);apply Yo;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_&Low&_);destruct NextOrder as(_&A&B&C&_);lia. }
destruct(Yb7F callee mid hp fp sp value Map Ptrs Order Call)as(Old&_).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(Ycm6 _ _ _ _ _ _ _ _ Chain Ceiling Seat(or_intror(or_intror eq_refl)))].
destruct(Ycm5 top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)as(Above&_);rewrite<-Mem;apply High;exact Above. }
assert(Incoming:Yj0 callee hp lo hi kinds live)by(unfold Yj0;rewrite Mem;exact Forest).
destruct Incoming as(Blocks&Graph&Values).
assert(Outcome:exists ks more descends,Yj0 mid next lo hi ks more/\ (forall n0,live n0 ->more n0/\ks n0=kinds n0) /\Ycm7(w2n hp)live more/\ Ya finish Ybv top/\Ya finish YeK(n2w(YaCe descends)) /\ Ycmr finish lo hi more descends/\ globals finish=globals mid/\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child&Result&ChildBound)|(p0&n0&hash&Result)].
- rewrite Result in Call,R.
destruct(YcmD callee mid hp fp sp child lo hi kinds live Map Ptrs Order Blocks Graph Values Call)as(end_heap&ks&more&Ptr&_&NewBlocks&NewGraph&NewValues&Live&Monotone&Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as<-.
destruct(YaCf false enter finish top child(n2w 0)(n2w 0) (w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md&Child&Global&Ch&_).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(Ycmp callee mid input size p0 n0 hash Code P N Call)as(ptr&len& -> & ->).
destruct(Bounds ptr len hash Result)as(L&H).
rewrite Result in R.
destruct(YaCf true enter finish top ptr len hash(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(FinalTop&Md& (CurP&CurN) &Global&Ch&_).
exists kinds,live,true;split.
+split.
*destruct Blocks as(Fit&Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
*exact(conj(Y8i _ _ hp _ _ Blocks Graph Old) (Y8j _ _ hp lo hi _ _ Blocks Values Old)).
+split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks&more&descends& (LayoutMid&GraphMid&ValuesMid) &Extends&NewAbove&FinalTop&Md&Payload&Global&Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply Ycw;[congruence|apply Ycw;[congruence|exact W]]. }
assert(NextT:YaH t next fp sp).
{ rewrite Exit;change(YaH finish next fp sp);unfold YaH;rewrite Global;exact Next. }
assert(Owned:Yqw t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Endian&_).
refine(Yck9 s t db originals n lo hi hp Db(proj1 Arena)_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(YckA s t originals hp n lo hi DbSize(proj2(Yck6 s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(Ycm3 s t hp next lo hi kinds live ks more top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(YcmA s t hp lo hi kinds live ks more top(frame::rest)Records Separated NewAbove(fun j J=>proj2(Extends j J))KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(Yj0 finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(Y8i _ _ next _ _ LayoutMid GraphMid KeepNew) (Y8j _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold Ya;rewrite(QaO.Ybf(strlit "db")YaH8 eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ intros v V;unfold Ya;rewrite(QaO.Ybf go_key YaH8 eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+destruct Payload as(p&n0&CurP&CurN&L&H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+destruct Payload as(child&Returned&Live);exists child;split.
*apply Final;[discriminate|discriminate|exact Returned].
*exact Live.
Qed.
End QaWi.
Module QaWj.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaVR QaP Qf8 QyZ Qaa.
Open Scope N_scope.
Local Lemma Ycmt limit kinds live(a b:word 64)i j:Yjl limit live kinds ->limit<=dimword 64 ->live a ->live b ->i+8<=YcX(kinds a) ->j+8<=YcX(kinds b) -> (a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros(Fit&SeparatedRanges)Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !Yo in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.
Local Lemma Ycmu kinds live addr:Y2A kinds live addr ->exists node off,live node/\addr=(node+n2w off)%w/\ off+8<=YcX(kinds node) /\ (off=0 \/ (kinds node=extension_block/\off=48) \/ (kinds node=branch_block/\exists i,i<16/\off=32+i*8)).
Proof.
intros(node&In&At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn[YcX];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn[YcX];lia|]]].
right;left;split;[exact Kind|reflexivity].
+destruct At as(i&Lt& ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn[YcX];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.
Local Lemma Ycmv kinds live addr:YcdU kinds live addr ->exists node off,live node/\addr=(node+n2w off)%w/\ off+8<=YcX(kinds node) /\48<=off.
Proof.
intros(node&start&In&Point&Seat).
destruct(kinds node)eqn:Kind;cbn[YTk]in Point;try discriminate Point;injection Point as<-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn[YcX];lia]].
Qed.
Lemma Ycmw limit kinds live(node addr:word 64)off:Yjl limit live kinds ->limit<=dimword 64 ->live node ->off+8<=YcX(kinds node) -> (off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->Y2A kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(Ycmu kinds live _ Observe)as(old&i&In& -> &Room&Role).
apply(Ycmt limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_&Ext)|(K&j&J&Eq)]];destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.
Theorem Ycmx(before after:Yxe)limit kinds live(node:word 64)off lo hi:Yjl limit live kinds ->limit<=dimword 64 ->live node ->off+8<=YcX(kinds node) ->(off=8 \/off=16 \/off=24) ->holds(Yk8 kinds live)before ->holds(YLf lo hi kinds live)before -> (forall a,a<>(node+n2w off)%w ->after a=before a) ->holds(Yk8 kinds live)after/\holds(YLf lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply Ycmw;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(Ycmv _ _ _ Observe)as(old&i&In& -> &Room&Lower).
apply(Ycmt limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.
Theorem Ycmy(before after:Yxe)limit kinds live(branch:word 64)lo hi:Yjl limit live kinds ->limit<=dimword 64 ->live branch ->kinds branch=branch_block ->holds(Yk8 kinds live)before ->holds(YLf lo hi kinds live)before ->Ycij lo hi 160(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) -> (forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->holds(Yk8 kinds live)after/\holds(YLf lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=YcX(kinds branch))by(rewrite Kind;cbn[YcX];lia).
assert(B:168+8<=YcX(kinds branch))by(rewrite Kind;cbn[YcX];lia).
assert(Below:forall node off,live node ->off+8<=YcX(kinds node) ->w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite Yo by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+destruct(Ycmu kinds live a Read)as(node&off&In& -> &Room&_).
exact(Below node off In Room).
+exact(Ycmw limit kinds live branch a 160 Layout Limit Live A(or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+exact(Ycmw limit kinds live branch a 168 Layout Limit Live B(or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(Ycij lo hi off(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+rewrite Kind in Value;injection Value as<-.
exact Span.
+assert(Fits:off+16<=YcX(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn[YTk]in Value;try discriminate Value;injection Value as<-;cbn[YcX];lia. }
assert(Old:forall i,i+8<=YcX(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(Ycmt _ _ _ _ _ _ _ Layout Limit In Live Room A(or_introl Ne)).
- exact(Ycmt _ _ _ _ _ _ _ Layout Limit In Live Room B(or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End QaWj.
