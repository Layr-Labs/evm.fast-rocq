From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0029 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0031 ProofBatch0030 ProofBatch0032 ProofBatch0026 ProofBatch0033 ProofBatch0023 ProofBatch0024 ProofBatch0017.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src Require combin.
From Galette.HOL.src.list.src Require list.
Module QrP.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qfu Qml Qa2t Qa28 Qpm QdI QPU Qa84 QaO Qa8A Qa89 Qa86 Qa87 Qa88.
Local Opaque Ykv.
Import Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o.
Import alignment.
Import Qa8G Qa8H Qa8J Qa8I Qfu Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a QfT Qj9 Qa8Y Qjy Qnf Qa8b Qa8d Qa8c Qa8Z Qa83 Qmx Qh1 Qfz Qpo Qa8L QpO QjP Qp8 Qa8T QqC QoC Qpl Qrp QbI Qiy QaY Qv9.
Theorem YbKR {F} (s t:state 64 F)hp fp sp pc ls rt value:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->lookup_code Yh(strlit "scratch_alloc")[ValWord(n2w 48)]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),t) ->let q:=Yqi(n2w 48)sp in value=ValWord q/\YaK t hp fp q/\Ybz hp fp q/\
w2n q+48<=w2n sp/\memory t=memory s/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros M P O L Run q;destruct(Yd2 _ _ _ _ _ _ _ _ YzS L)as(n& [= <-] &Arg& ->).
assert(A:Y8(set_locals ls(dec_clock s)))by(exists hp,fp,sp;exact(conj P O)).
destruct(YaBj(set_locals ls(dec_clock s))t(n2w 48)value A(proj1 M)Arg Run)as(hh&ff&ss&P2&O2).
destruct(YyZ(n2w 48) (set_locals ls(dec_clock s))t value(proj1 M)Arg Run)as(p&f&Sp&Fp&Above&Room& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in Sp;rewrite(proj2(proj2 P))in Sp;injection Sp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp;rewrite(proj1(proj2 P))in Fp;injection Fp as<-.
change(globals t=globals s|+ (strlit "scratch_ptr",ValWord q))in G.
assert(Pt:YaK t hp fp q).
{ unfold YaK;rewrite G,!FLOOKUP_UPDATE;destruct P as(H&Fp&Sp);auto. }
destruct P2 as(H&Fp&Sp);rewrite(proj1 Pt)in H;injection H as<-;rewrite(proj1(proj2 Pt))in Fp;injection Fp as<-;rewrite(proj2(proj2 Pt))in Sp;injection Sp as<-.
destruct O as(_&_&_&Order&_);exact(conj eq_refl(conj Pt(conj O2(conj(Room Order)(conj Mem G))))).
Qed.
End QrP.
Module QrQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP.
Import combin.
Definition field_address key off:exp 64:=Op Add[Var Local key;panLang.Const off].
Inductive field_source:=field_literal(w:word64)|field_local(key:decname).
Definition YbKS f:exp 64:=match f with field_literal w=>panLang.Const w|field_local k=>Var Local k end.
Definition field_value {F} (s:state 64 F)f:=match f with field_literal w=>Some(ValWord w)|field_local k=>FLOOKUP(locals s)k end.
Fixpoint constructor_tail key(fs:list(word64*field_source)):prog 64:=match fs with[]=>panLang.Return(Var Local key)|(off,f)::rest=>Seq(panLang.Store(field_address key off)(YbKS f))(constructor_tail key rest)end.
Fixpoint YbKT {F} (s:state 64 F)base(fs:list(word64*field_source)) (addr:word64) (old:word_lab 64):option(word_lab 64):=match fs with[]=>Some old|(off,f)::rest=>match field_value s f with|Some(Val v)=>YbKT s base rest addr(if decide(addr=(base+off)%w)then v else old)
|_=>None end end.
Lemma YbKU {F} (s t:state 64 F)base fs addr old:locals s=locals t ->YbKT s base fs addr old=YbKT t base fs addr old.
Proof. intros L;induction fs as[|[off f]rest IH]in old|-*;[reflexivity|].
cbn[YbKT];assert(E:field_value s f=field_value t f)by(destruct f;cbn[field_value];congruence).
rewrite E;destruct(field_value t f)as[[]|];auto. Qed.
Lemma YbKV {F} key fs(s t:state 64 F)base ret:Ya s key base -> (forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->forall a,YbKT s base fs a(memory s a)=Some(memory t a).
Proof.
induction fs as[|[off f]rest IH]in s|-*;intros W Values Run a.
- cbn[constructor_tail]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite W in Run;destruct(_<=?_);[now injection Run as _<-|discriminate].
- destruct(Values off f(or_introl eq_refl))as(v&V).
change(evaluate(Seq(panLang.Store(field_address key off)(YbKS f))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
assert(A:eval s(field_address key off)=Some(ValWord(base+off)%w))by(exact(Ybe s key base off W)).
assert(B:eval s(YbKS f)=Some(Val v))by(destruct f;exact V).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(u:=st)in Run end.
cbn[YbKT];rewrite V;rewrite(YbKU s u base rest a _ eq_refl).
assert(Update:memory u a=(if decide(a=(base+off)%w)then v else memory s a))by(unfold u;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence).
rewrite<-Update;eapply IH;[exact W|intros i g Member;apply(Values i g);right;exact Member|exact Run].
Qed.
End QrQ.
Module QrZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP.
Import combin.
Import QrQ.
Theorem YbKW {F} key fs(s t:state 64 F)base ret:Ya s key base ->(forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->forall off f,In(off,f)fs ->memaddrs s(base+off)%w.
Proof.
induction fs as[|[i g]rest IH]in s|-*;intros W Values Run off f Member;[contradiction|].
destruct(Values i g(or_introl eq_refl))as(v&V).
assert(A:eval s(field_address key i)=Some(ValWord(base+i)%w))by(exact(Ybe s key base i W)).
assert(B:eval s(YbKS g)=Some(Val v))by(destruct g;exact V).
change(evaluate(Seq(panLang.Store(field_address key i)(YbKS g))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
destruct Member as[Pair|Member];[injection Pair as<- <-;exact Valid|].
lazymatch type of Run with evaluate(_,?st)=_=>exact(IH st W(fun j h Inside=>Values j h(or_intror Inside))Run off f Member)end.
Qed.
End QrZ.
Module Qbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qau QbH Qaf.
Lemma Ya2 {F} p(s:state 64 F)q u:reached p s q u ->
(p=q/\ s=u) \/exists a t,child_run p s a t/\ reached a t q u.
Proof.
induction 1;[left;auto|right;destruct IHreached as[(-> & ->)|(a&t&A&Tail)]].
- exists q,u;split;[assumption|constructor].
- exists a,t;split;[exact A|eapply reached_child;eassumption].
Qed.
Definition YbKX {F} (p:prog 64) (s:state 64 F):=forall u,reached p s(Yi guestFn_state_init)u ->Y8 u.
Definition Y4U {F} p:=forall s:state 64 F,mapped s ->Y8 s ->YbKX p s.
Definition excluded:=excludes_site Y0E Ynm.
Lemma YbKY {F} p(s:state 64 F):code s=Yh ->excluded p=true ->YbKX p s.
Proof.
intros C E u R;pose proof(YaU _ _ state_init_exclusions _ _ _ _ C E R)as Off;discriminate Off.
Qed.
Lemma YbKZ {F} p(s:state 64 F):Y0E p=false ->
(forall q u,child_run p s q u ->YbKX q u) ->YbKX p s.
Proof.
intros Off Step u R;destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&b&A&B)].
- discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma YbKa {F} p:excluded p=true ->@Y4U F p.
Proof. intros Q s M _;apply YbKY;[exact(proj1 M)|exact Q]. Qed.
Lemma YbKb {F} k sh e p:@Y4U F p ->@Y4U F(Dec k sh e p).
Proof.
intros Path s M A;apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma YbKc {F} a b:Y0E(Seq a b)=false ->
@Y4U F a -> @Y4U F b ->
(forall s t:state 64 F,mapped s ->Y8 s ->evaluate(a,s)=(None,t) ->Y8 t) ->
@Y4U F(Seq a b).
Proof.
intros Off L R Keep s M A;apply YbKZ;[exact Off|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YQ;eassumption|eapply Keep;eassumption].
Qed.
Lemma YbKd {F} (s:state 64 F)f args pc ls rt:code s=Yh ->Ynm f=true ->entry_call s f args pc ls rt ->YbKX pc(set_locals ls(dec_clock s)).
Proof.
intros C Filt E;apply YbKY;[exact C|exact(Yer _ _ state_init_exclusions _ _ _ _ _ _ C E Filt)].
Qed.
Lemma YbKe {F} k sh f args p:Ynm f=true ->
@YaD3 F f -> @Y4U F p ->@Y4U F(DecCall k sh f args p).
Proof.
intros Off Keep Path s M A;apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst.
- eapply YbKd;[exact(proj1 M)|exact Off|eassumption].
- match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Cl);rewrite(proj1 M)in L end.
apply Path.
+match goal with E:evaluate(_,?entry)=_|- _=>exact(YQ _ entry _ _ E M)end.
+match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
End Qbj.
Module QmV.
Import Base Classical.
Import string.
Import mlstring.
Import QbH Qa3K.
Definition YbKf:=map strlit[
"sha256_init";"keccak_init";"ssz_init";"keccak_f1600";
"keccak_absorb_block";"memcpy";"memzero";"keccak256";
"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";
"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";
"blake2_init";"header_init";"heap_mark";"st_be32";
"bswap64";"st_be64";"addr_from_words";"fork_init";
"ssz_fail";"ssz_split_var_list";"decode_bytes_list";"ssz_check_offsets";
"udivmod";"ssz_fixed_list_count";"decode_payload";"decode_requests";
"decode_stateless_input";"input_blob";"host_input_byte";"host_input_le32";
"precheck_host_ssz_header";"decode_host_input";"ceil_log2";"max";
"sha256_pair";"st_le32";"st_le64";"mix_in_length";
"pack_bytes";"htr_u64_at"].
Definition YbKg:=fold_left Yqn YbKf Yafd.
Lemma YbKh {F} : @YOp F YbKg.
Proof. exact(@YaD9 F _ _(@Yafe F)). Qed.
End QmV.
Module QvU.
Import Base Classical.
Import string.
Import mlstring.
Import QbH QmV QF0.
Definition YbKi:=map strlit["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition Yy6:=fold_left YafY YbKi YbKg.
Lemma YIE {F} : @YOp F Yy6.
Proof. exact(@Yafa F _ _(@YbKh F)). Qed.
Lemma YbKj:forallb Yy6 YbKi=true.
Proof. vm_compute;reflexivity. Qed.
End QvU.
Module Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QvU QbH Qau QN QT QQ Qik Qyv Qqj QkK.
Definition Yf3:=panLang.Call(Some(None,None)) (strlit "mem_init") [] :prog 64.
Definition YbKk:=match Ya1X with Seq _ tail=>tail|other=>other end.
Lemma YbKl:FLOOKUP Yh(strlit "mem_init")=Some([],(Yi guestFn_mem_init,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma Yx1 {F} (s t:state 64 F) :mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf3,s)=(None,t) ->Y8 t.
Proof.
intros M Base E;unfold Yf3 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;unfold lookup_code in E;rewrite YbKl in E;destruct(_&&_)%bool;[|discriminate E].
destruct(N.eqb(clock s)0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yi guestFn_mem_init,_))as[[exit|]u]eqn:B;[destruct exit|];try discriminate.
destruct(negb _);[discriminate|injection E as<-].
match type of B with evaluate(_,?start)=_=>exact(YaBh start _ _ Base B)end.
Qed.
End Qj1.
Module Qkc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcd Qj1 QmV QbH Qau Qad QQ QT QaN QaB Qam QaZ Qay.
Definition YTe(f:funname):bool:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Definition YbKm key:=List.forallb(entry_ok key YTe)(functions guestAst).
Example checked_scratch_keys:YbKm(strlit "keccak_st") &&YbKm(strlit "keccak_pad")=true.
Proof. vm_compute;reflexivity. Qed.
Definition YEk:=match Yi guestFn_main with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Example checked_main_suffix:keeps_key(strlit "keccak_st")YTe YEk&&keeps_key(strlit "keccak_pad")YTe YEk=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbKn {F} (s u:state 64 F)st pad frontier p:code s=Yh ->Yb5 s st pad frontier ->reached YEk s p u ->Yb5 u st pad frontier.
Proof.
intros C(S&P&Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
destruct(proj1(Bool.andb_true_iff _ _)checked_main_suffix)as(Qs&Qp).
pose proof(proj2(Yal _ _ Cs YEk s p u C Qs R))as L.
pose proof(proj2(Yal _ _ Cp YEk s p u C Qp R))as M.
unfold Yb5;rewrite L,M;auto.
Qed.
Definition Ymr:=discard "sha256_init"[].
Definition YmX:=discard "keccak_init"[].
Example main_scratch_prefix:Yi guestFn_main=Seq Yf3(Seq Ymr(Seq YmX YEk)).
Proof. reflexivity. Qed.
End Qkc.
Module Qan.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcd Qj1 QmV QbH Qau Qad QQ QT QaN QaB Qam QaZ Qay QU Qkc Qaw Qua Qfu QpB QaP Qbb QeA.
Local Opaque evaluate Yh.
Lemma YbKo {F} (s a:state 64 F):code s=Yh ->evaluate(Yf3,s)=(None,a) ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord(base_addr s)).
Proof.
intros C E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YbKl L)as ->.
unfold Yi in B;cbn[guestFn_mem_init body]in B.
do 3(rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B;rewrite(evaluate_eqn(Assign _ _ _))in B;cbn[evaluate_body eval]in B;match type of B with context[if ?c then _ else _]=>destruct c end;[|discriminate B]).
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;destruct(_<=?_)in B;[injection B as _<-|discriminate B].
cbn[empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbKp {F} (s t:state 64 F)hp:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(Ymr,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab(Yab hp(n2w 64))(n2w 128))).
Proof.
intros C Hp Hi E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yh(strlit "sha256_init")=Some([],(Yi guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaD(Yls(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaD(Yls(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ysx entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yab hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ysx a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(Yl7 b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
cbn[set_locals empty_locals globals];rewrite G2,!FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yc9:word 64:=n2w 2701132160.
Definition Yc8:word 64:=n2w 2701132360.
Definition YG:word 64:=n2w 2701132496.
Theorem Y7u {F} (s a b c:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf3,s)=(None,a) ->evaluate(Ymr,a)=(None,b) ->evaluate(YmX,b)=(None,c) ->forall p u,reached YEk c p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mem Sha Sponge p u Path.
pose proof(YQ _ _ _ _ Mem M)as Ma.
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
pose proof(YbKo s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(YbKp a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YbE _ _ _ _ _ Sponge Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yh(strlit "keccak_init")=Some([],(Yi guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn L)as ->.
destruct(YbIo(set_locals ls(dec_clock b))z _ rv(proj1 Mb)Hb ltac:(vm_compute;discriminate)B)as(Layout&Rest).
refine(YbKn _ _ _ _ _ _(proj1 Mc)_ Path).
exact Layout.
Qed.
End Qan.
Module Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbH Qau QN QT QQ Qik Qyv Qqj.
Import QkK QvU QlQ Qpc Qa3K.
Local Opaque Yh evaluate.
Lemma YbKq {F} (s t:state 64 F) :mapped s ->Y8 s ->evaluate(Ygs,s)=(None,t) ->Y8 t.
Proof.
intros M A E;unfold Ygs in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- destruct(negb _);[discriminate|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
exact(YIE(strlit "decode_host_input")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)_ _ M A B).
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_&&_)%bool;[|discriminate].
exfalso;eapply(Y7l Ya1Z);[reflexivity|exact E].
Qed.
Lemma Yae {F} ds(s t:state 64 F) :evaluate_decls s ds=Some t ->base_addr t=base_addr s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
End Qav.
Module Qa9K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qau QbH Qaf Qbj Qa3K Qa4 QqL.
Lemma YbKr {F} a b:Y0E(Seq a b)=false ->@Y4U F a ->excluded b=true ->@Y4U F(Seq a b).
Proof.
intros Off Left Right s M A;apply YbKZ;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YbKY;[exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma YbKs {F}:@Y4U F(Yi guestFn_state_init).
Proof.
intros s M A u R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(p&t&Step&Tail)];[exact A|].
assert(C:code t=Yh)by(rewrite(Ylt _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)).
refine(YbKY p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque Yh evaluate Yi.
Lemma YbKt {F} kind f args ps body rt:FLOOKUP Yh f=Some(ps,(body,rt)) ->@Y4U F body ->
(match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true ->
@Y4U F(panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
- eapply YbKY;[rewrite(Ylt _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent Yi.
Theorem YbKu {F}:@Y4U F(Yi guestFn_run_attempt).
Proof.
unfold Yi;cbn[guestFn_run_attempt body].
repeat first[apply YbKb|eapply YbKe;[reflexivity|first[apply Yafh|apply Yafj|apply Yafi]|]
|eapply YbKr;[reflexivity| |vm_compute;reflexivity]
|eapply YbKc;[reflexivity|apply YbKa;vm_compute;reflexivity| |intros st fin M A E;eapply(Yv9 Yafd Yafe _ _ st fin None M A E Logic.I);reflexivity]
|eapply YbKt;[exact(proj1 attempt_decls)|exact(@YbKs F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End Qa9K.
Module Qa9L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qau QbH Qaf Qa9K Qbj Qa02.
Example attempt_unary:Ya2u "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=unfold Yi;cbn[fn body];repeat apply YbKb;eapply YbKr;[reflexivity| |reflexivity];eapply YbKt;[exact decl|exact path|reflexivity].
Theorem YbKv {F}:@Y4U F(Yi guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as(D1&D2&D3&D4&D5&D6&D7&D8).
assert(P1:@Y4U F(Yi guestFn_attempt_l1))by(wrapper_path guestFn_attempt_l1 attempt_unary(@YbKu F)).
assert(P2:@Y4U F(Yi guestFn_attempt_l2))by(wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@Y4U F(Yi guestFn_attempt_l3))by(wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@Y4U F(Yi guestFn_attempt_l4))by(wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@Y4U F(Yi guestFn_attempt_l5))by(wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@Y4U F(Yi guestFn_attempt_l6))by(wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@Y4U F(Yi guestFn_attempt_l7))by(wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End Qa9L.
Module QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qau QbH Qaf Qbj Qa3K Qa4 QqL.
Import Parameters SourceSemantics.
Import Qav Qa9K Qa9L Qa02 Qqj QkK Qj1 QvU QG.
Local Opaque Yh evaluate Yi.
Lemma YbKw {F} k sh f args p ps body rt:FLOOKUP Yh f=Some(ps,(body,rt)) ->@Y4U F body ->excluded p=true ->
@Y4U F(DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
- exact(YbKY _ _(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))Tail).
Qed.
Definition YnL:=match Ypg with Seq _ b=>b|_=>Skip end.
Lemma YbKx {F}:@Y4U F YnL.
Proof.
destruct wrapper_declarations as(_&_&_&_&_&_&_&D).
unfold YnL,Ypg;cbn[guestFn_main body].
repeat first[apply YbKb|eapply YbKw;[exact D|exact(@YbKv F)|reflexivity]
|eapply YbKe;[reflexivity|apply Yafb|]
|eapply YbKc;[reflexivity|apply YbKa;vm_compute;reflexivity| |first[apply YbKq|intros st fin M A E;refine(Yv9 Yy6 YIE _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma YbKy {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YbKX Ypg s.
Proof.
intros M Base;change Ypg with(Seq Yf3 YnL);apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply YbKY;[exact(proj1 M)|reflexivity].
- apply YbKx;[eapply YQ;eassumption|eapply Yx1;eassumption].
Qed.
Theorem YbKz {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YbKX QG.entry_call s.
Proof.
intros M Base;apply YbKZ;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
exact(YbKy(set_locals ls(dec_clock s))M Base).
Qed.
Import panProps.
Import Qaj.
Local Transparent Yh.
Local Opaque guestAst.
Lemma YbL0 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->forall st,reached QG.entry_call(set_clock k s0)(Yi guestFn_state_init)st ->Y8 st.
Proof.
intros D;apply(YbKz(set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)].
- exact(Qav.Yae _ _ _ D).
Qed.
End QcU.
Module Qi3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax.
Definition heap_observer(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yb21).
Example observer_table:forallb(YaG heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f Yb21 ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yh.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YUe root start lower.
Let Valid p(s:state 64 F):=Yhm p=true/\(lower<=clock s ->Ygg s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma YbL1 p s q u:reached root start p s ->Yhm p=true ->child_run p s q u ->Yb26 lower q u.
Proof.
intros Site Pure Edge;destruct(Yb2S p s q u Edge(YP _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Ywf root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yb2T root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma YbL2 p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->Ygg u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YAr _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbL1 _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbL1 _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbL1 _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbL1 _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YbL3:Ygg start ->Yhm root=true ->forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->Ygg s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(Yb2S _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbL2 _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(Yer heap_observer writer_family observer_table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+right;exact(YDu heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaU heap_observer writer_family observer_table p s p s(YP _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
End Qi3.
Module QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll.
Definition Yjn f:=bool_decide(f=strlit "mem_init").
Example post_init_marks:YjY[]YnL=true.
Proof. vm_compute;reflexivity. Qed.
End QfR.
Module QfX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco.
Theorem YbL4 {F} root(start:state 64 F):code start=Yh ->base_addr start=n2w sourceBase ->Ygg start ->Yhm root=true ->YjY[]root=true ->forall p s,reached root start p s ->heap_observer p=true ->Ygg s.
Proof.
intros C B Init Pure Checked;assert(Releases:YUe root start 0).
{ apply(Yb2I root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(YbL3 root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(YbL3 root start 0 C B Releases Init Pure p s Path Mark(N.le_0_l _)).
Qed.
Import SourceSemantics.
Import QfR.
Example init_excludes_heap_observer:forallb(YaG heap_observer Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:Yhm YnL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbL5 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->heap_observer p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU heap_observer Yjn init_excludes_heap_observer Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);apply(YbL4 YnL a(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))))post_init_heap_frame post_init_marks p u More Mark)end.
Qed.
Local Transparent Yh.
Local Opaque guestAst.
Theorem Yvw {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YUe QG.entry_call s 0.
Proof.
intros M Base;apply(Yb2H QG.entry_call s 0(proj1 M)eq_refl).
intros k sh tail st Visit Earlier;exact(YbL5 s st(DecCall k sh(strlit "heap_mark")[]tail)M Base eq_refl Visit).
Qed.
End QfX.
Module Qsc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs Qco Qqp.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition YXT lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->Y7z r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition YbL6 lower p(s:state 64 F):=forall q u,child_run p s q u ->YXT lower q u.
Definition YbL7 p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma YbL8 kind key v(s:state 64 F):(forall k,List.In k keys ->Yayz k(Some(kind,key))=true) ->valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees(globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem YbL9 lower kind f args(s:state 64 F):YbL7(Call kind f args) ->YbL6 lower(Call kind f args)s ->YXT lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
apply YbL8;[|exact(Child I ltac:(destruct k;exact Lower)Range)].
intros x In;specialize(Q x In);change((true&& (Yayz x(Some(k,key)) &&match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true)in Q.
apply andb_true_iff in Q as[_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:H in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem YbLA lower key shape f args q(s:state 64 F):YbL6 lower(DecCall key shape f args q)s ->YXT lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Child I Lower Range)].
destruct(_&&_)%bool eqn:H;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as<- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
Lemma YbLB lower p(s:state 64 F):code s=Yh ->
(forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->YXT lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(Yar _ _(Yb2C k) (p,s)C(Safe k In)_ _ E).
Qed.
Theorem YbLC lower p(s:state 64 F):code s=Yh ->YbL7 p ->YbL6 lower p s ->YXT lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply YbLB;[exact C|intros k H;exact(Q k H)]|apply YbL9;assumption|apply YbLA;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+injection E as<- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body I Low Range)].
all:refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End GlobalTransfer.
End Qsc.
Module Qa9M.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import Qss QbI Qau QqO Qag QN.
Open Scope N_scope.
Local Opaque Yh evaluate Yaz9 Y8 YazH.
Definition YbLD {a} (r:option(panSem.result a)):=match r with|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem YbLE {F} f vs pc ls sh(s t:state 64 F)r:List.In f Yaz9 ->lookup_code Yh f vs=Some(pc,(ls,sh)) ->code s=Yh ->base_addr s=n2w sourceBase ->Y8 s ->YazH f(set_locals ls s) ->evaluate(pc,set_locals ls s)=(r,t) ->YbLD r ->Y8 t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as[[| | | |val|tag x|ev]|];cbn[YbLD]in Res;try exact(False_rect _ Res).
- exact(@YazI F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YazB(set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition YbLF p:=forall k,List.In k YIz ->keeps_key k(fun _=>true)p=true.
Lemma YbLG:forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))Yaz9)(Yb2N k))YIz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbLH(names keys:list mlstring) (writers:mlstring->list mlstring):forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))names)(writers k))keys=true ->forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k)in T;[|exact K].
apply forallb_forall with(x:=f)in T;[|exact W].
apply existsb_exists in T as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma YbLI k f:List.In k YIz ->List.In f(Yb2N k) ->List.In f Yaz9.
Proof. exact(YbLH Yaz9 YIz Yb2N YbLG k f). Qed.
Local Opaque Yb2N YIz.
Theorem YbLJ f ps p rt:FLOOKUP Yh f=Some(ps,(p,rt)) ->List.In f Yaz9 \/YbLF p.
Proof.
intros L;destruct(classic(List.In f Yaz9))as[In|Outside];[left;exact In|right].
intros k K;destruct(Yb2O k f ps p rt L)as[W|OK];[exfalso;exact(Outside(YbLI k f K W))|exact OK].
Qed.
End Qa9M.
Module Qkp.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM QqO Qsc Qao Qow Qa9M Qau QdA QbI Qss.
Definition YbLK(g:fmap mlstring(panSem.v 64)):=exists hp fp sp,
(FLOOKUP g(strlit "heap_ptr")=Some(ValWord hp) /\ FLOOKUP g(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP g(strlit "scratch_ptr")=Some(ValWord sp)) /\Ybz hp fp sp.
Lemma YbLL g h:(forall k,List.In k YIz ->FLOOKUP h k=FLOOKUP g k) ->YbLK g ->YbLK h.
Proof.
intros Eq(hp&fp&sp& (H&F&S) &Order);exists hp,fp,sp;split;[|exact Order].
rewrite !Eq by(cbn[YIz List.map List.In];auto);auto.
Qed.
Definition Yqq:=YbL7 YIz.
Definition YbLM {F} p(s:state 64 F)q u:=exists f args ls sh,List.In f Yaz9/\YN p f args/\QJ.entry_call s f args q ls sh/\u=set_locals ls(dec_clock s).
Definition YbLN f:=match FLOOKUP Yh f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb YbLN Yaz9=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma YbLO {F} p(s:state 64 F)q f args ls sh:YN p f args ->QJ.entry_call s f args q ls sh ->code s=Yh ->Yqq q \/YbLM p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[body rt]]|]eqn:D;[|discriminate];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Qa9M.YbLJ _ _ _ _ D)as[W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
Qed.
Lemma YbLP {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yh ->Yqq p ->Yqq q \/YbLM p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q].
all:try solve[left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;tauto|left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply YbLO;[split;reflexivity|exact H|exact C].
- eapply YbLO;[split;reflexivity|exact H|exact C].
- left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Definition YbLQ {F} root(start:state 64 F):=forall p s f args b ls sh,reached root start p s ->YN p f args ->QJ.entry_call s f args b ls sh ->Y8 s ->YazH f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbLQ root start.
End Post.
End Qkp.
Module Qix.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qi3 Qkp Qsc Qss Qau.
Definition Yl4 f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yaz9).
Lemma YbLR f:List.In f Yaz9 ->Yl4 f=true.
Proof. intro In;unfold Yl4;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yh.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLQ root start.
Let Valid p(s:state 64 F):=Yqq p/\Y8 s.
Let Closed p:=excludes_site heap_observer Yl4 p=true.
End Reach.
End Qix.
Module Qsa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag.
Import QfR.
Lemma YbLS:Yqq YnL.
Proof.
intros key In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qsa.
Module Qxe.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM QqO Qsc Qao Qow Qa9M Qau QdA QbI Qss Qkp Qi3 Qix Qax.
Local Opaque Yh guestAst evaluate.
Definition YbLT {F} root(start:state 64 F)lower:=forall p s f args b ls sh,reached root start p s ->YN p f args ->QJ.entry_call s f args b ls sh ->lower<=clock s ->Y8 s ->YazH f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbLT root start lower.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLT root start lower.
Let Valid p(s:state 64 F):=Yqq p/\(lower<=clock s ->Y8 s).
Let Closed p:=excludes_site heap_observer Yl4 p=true.
End Reach.
End Qxe.
Module QkV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpw Qpj QdA QLf Qcs QLb QG Qag QlN.
Definition mark_key:=strlit "mark".
Definition YbLU f(args:list(exp 64))k:=bool_decide(f=strlit "scratch_mark") &&bool_decide(k=mark_key) &&match args with[]=>true|_=>false end.
Definition YbLV f:=bool_decide(f=strlit "_decode_witness_node_mpt").
Definition YbLW(args:list(exp 64)):=match args with[Var Local k]=>bool_decide(k=mark_key)|_=>false end.
Definition YbLX live f args:=(negb(bool_decide(f=strlit "scratch_release") &&YbLW args) ||live) &&
(negb(YbLV f) ||(live&&match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)).
Definition YbLY p:=Ygp mark_key p&&keeps_key YXR Yb6B p.
Definition YbLZ k:=negb(bool_decide(k=mark_key)).
Definition YbLa live k f args:=YbLU f args k|| (live&&YbLZ k&&Yb6B f).
Fixpoint check_live live(p:prog 64):bool:=match p with|Seq a b=>check_live live a&&check_live(live&&YbLY a)b|If _ a b=>check_live live a&&check_live live b|While _ b=>check_live(live&&YbLY b)b|Dec k _ _ b=>check_live(live&&YbLZ k)b|DecCall k _ f args b=>YbLX live f args&&check_live(YbLa live k f args)b|panLang.Call(Some(_,Some(_, (k,b))))f args=>YbLX live f args&&check_live(live&&YbLZ k&&Yb6B f)b|panLang.Call _ f args=>YbLX live f args|_=>true end.
Definition YbLb(d:funname*(list(varname*shape)*(prog 64*shape))):=check_live(YbLV(fst d))(fst(snd(snd d))).
Example guest_live_mark_checked:forallb YbLb(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QkV.
Module Qa9N.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpw Qpj QdA QLf Qcs QLb QG Qag QlN QkV.
Section Capture.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YbLc(s:state 64 F):=exists st sh q v,reached root start(DecCall mark_key sh(strlit "scratch_mark")[]q)st/\clock s<clock st/\
FLOOKUP(globals s)YXR=FLOOKUP(globals st)YXR/\
FLOOKUP(globals st)(strlit "scratch_ptr")=Some v/\FLOOKUP(locals s)mark_key=Some v.
Definition YbLd live s:=live=true ->YbLc s.
Lemma YbLe(s t:state 64 F):clock t<=clock s ->FLOOKUP(globals t)YXR=FLOOKUP(globals s)YXR ->FLOOKUP(locals t)mark_key=FLOOKUP(locals s)mark_key ->YbLc s ->YbLc t.
Proof.
intros C G L(st&sh&q&v&Site&Early&Frame&Scratch&V).
exists st,sh,q,v;rewrite G,L;split;[exact Site|split;[lia|auto]].
Qed.
Lemma YbLf(s t:state 64 F)k v:YbLZ k=true ->clock t<=clock s ->FLOOKUP(globals t)YXR=FLOOKUP(globals s)YXR ->YbLc s ->YbLc(set_var k v(set_locals(locals s)t)).
Proof.
intros Dif C G;apply(YbLe s);[exact C|exact G|].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|N];[|reflexivity].
unfold YbLZ in Dif;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate.
Qed.
Lemma YbLg p(s t:state 64 F)live r:code s=Yh ->YbLd live s ->evaluate(p,s)=(r,t) ->resumes r ->YbLd(live&&YbLY p)t.
Proof.
intros C Life Run Ok H;apply andb_true_iff in H as[Live Both];apply andb_true_iff in Both as[Local Frame].
exact(YbLe s t(evaluate_clock _ _ _ _ Run)(Yb6C _ _ _ _ C Frame Run)
(YlD mark_key _ Local _ _ _ Run Ok)(Life Live)).
Qed.
Local Opaque Yh evaluate.
Lemma YbLh(s u:state 64 F)f args b ls rt res:code s=Yh ->QJ.entry_call s f args b ls rt ->Yb6B f=true ->evaluate(b,set_locals ls(dec_clock s))=(res,u) ->FLOOKUP(globals u)YXR=FLOOKUP(globals s)YXR.
Proof.
intros C Enter Pure Run;pose proof(YAn _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure)as B.
exact(Yb6C b(set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma YbLi k sh f args q(s u:state 64 F)b ls rt val live:code s=Yh ->reached root start(DecCall k sh f args q)s ->YbLd live s ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->YbLd(YbLa live k f args)(set_var k val(set_locals(locals s)u)).
Proof.
intros C Site Life Enter Run Q;pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock u<=clock s-1)in Spent.
unfold YbLa in Q;apply orb_true_iff in Q as[Capture|Pass].
- unfold YbLU in Capture;apply andb_true_iff in Capture as[Pair A];apply andb_true_iff in Pair as[Fn Key].
apply bool_decide_spec in Fn,Key;subst f k;destruct args;[|discriminate A].
pose proof(Yb2m ScratchMark _[]_ _ _ s u val eq_refl eq_refl C Enter Run)as Mark.
pose proof Enter as(vs&A0&L0&Tick).
exists s,sh,q,val;split;[exact Site|split;[change(clock u<clock s);lia|split]].
+exact(YbLh s u(strlit "scratch_mark") []b ls rt _ C Enter eq_refl Run).
+split;[exact Mark|cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- apply andb_true_iff in Pass as[Both Pure];apply andb_true_iff in Both as[On Dif].
exact(YbLf s u k val Dif ltac:(lia)(YbLh s u f args b ls rt _ C Enter Pure Run)(Life On)).
Qed.
End Capture.
End Qa9N.
Module Qa9O.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpw Qpj QdA QLf Qcs QLb QG Qag QlN QkV Qa9N.
Local Opaque guestAst.
Lemma YbLj {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->check_live(YbLV f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_live_mark_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Section Path.
Context {F:Type} (root:prog 64) (start:state 64 F).
Let Life:=YbLd root start.
Lemma YbLk(s:state 64 F)f args b ls sh live:code s=Yh ->QJ.entry_call s f args b ls sh ->YbLX live f args=true ->Life live s ->Life(YbLV f)(set_locals ls(dec_clock s)).
Proof.
intros C Enter Check Old Fwd;unfold YbLX in Check;rewrite Fwd in Check;apply andb_true_iff in Check as[_ Q].
change((live&&match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)%bool=true)in Q.
apply andb_true_iff in Q as[On Q];destruct args as[|x[|y[|z[|e[|a xs]]]]];try discriminate Q.
destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;rewrite Q in Enter.
unfold YbLV in Fwd;apply bool_decide_spec in Fwd;subst f.
destruct(Yb2o s x y z(Var Local mark_key)b ls sh Enter C)as(v&Eval&M).
apply(YbLe root start s);[cbn[clock set_locals dec_clock set_clock];lia|reflexivity| |exact(Old On)].
change(FLOOKUP ls mark_key=FLOOKUP(locals s)mark_key);change(FLOOKUP(locals s)mark_key=Some v)in Eval;rewrite Eval;exact M.
all:try(destruct e;try destruct v;discriminate Q).
Qed.
Variable Checked:check_live false root=true.
Variable Code:code start=Yh.
Theorem YbLl p s:reached root start p s ->exists live,check_live live p=true/\ Life live s.
Proof.
intro Site;induction Site.
- exists false;split;[exact Checked|discriminate].
- destruct IHSite as(live&Q&Lives);pose proof(YP _ _ Code _ _ Site)as C.
destruct H;cbn[check_live]in Q.
+exists(live&&YbLZ x);split;[exact Q|intro Hk;apply andb_true_iff in Hk as[On Dif];exact(YbLf root start s s x val Dif(N.le_refl _)eq_refl(Lives On))].
+exists live;apply andb_true_iff in Q;tauto.
+exists(live&&YbLY p);apply andb_true_iff in Q;split;[tauto|exact(YbLg root start p s u live None C Lives H I)].
+exists live;apply andb_true_iff in Q;destruct(negb _);tauto.
+exists(YbLV f);split;[exact(YbLj s _ _ _ _ _ C H)|].
eapply(YbLk s f args body ls rt live C H);[|exact Lives].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
+exists(YbLV f);split;[exact(YbLj s _ _ _ _ _ C H)|apply andb_true_iff in Q as[QC _];exact(YbLk s f args body ls rt live C H QC Lives)].
+exists(live&&YbLY p);split;[exact Q|intro On].
apply andb_true_iff in On as[On _];apply(YbLe root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+exists(live&&YbLY p);split.
*cbn[check_live];rewrite<-Bool.andb_assoc,Bool.andb_diag;exact Q.
*apply(YbLg root start p(dec_clock s)u live r C);[intro On|exact H2|destruct H3 as[->| ->];exact I].
apply(YbLe root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+exists(live&&YbLZ key&&Yb6B f);apply andb_true_iff in Q;split;[tauto|].
intro Pass;apply andb_true_iff in Pass as[Pair Pure];apply andb_true_iff in Pair as[On Dif].
pose proof(evaluate_clock _ _ _ _ H0)as Time;change(clock u<=clock s-1)in Time.
exact(YbLf root start s u key exn Dif ltac:(lia)(YbLh s u f args body ls rt _ C H Pure H0)(Lives On)).
+exists(YbLa live key f args);apply andb_true_iff in Q;split;[tauto|eapply(YbLi root start);eassumption].
Qed.
End Path.
End Qa9O.
Module Qx6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpw Qpj QdA QLf Qcs QLb QG Qag QlN QkV Qa9N QpR Qa9O Qao Qkp Qau QjL.
Local Opaque Yh guestAst evaluate.
Lemma YbLm p live:check_live live p=true ->YN p(strlit "scratch_release")[Var Local mark_key] ->live=true.
Proof.
destruct p;cbn[YN];try contradiction;intros Q[-> ->];cbn[check_live]in Q.
- assert(K:YbLX live(strlit "scratch_release")[Var Local mark_key]=true).
{ destruct o as[[dst[[tag[key h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto. }
change((live&&true)%bool=true)in K;apply andb_true_iff in K;tauto.
- apply andb_true_iff in Q as[K _];change((live&&true)%bool=true)in K;apply andb_true_iff in K;tauto.
Qed.
Lemma YbLn {F} root(start s:state 64 F)p b ls sh w:code start=Yh ->check_live false root=true ->reached root start p s ->YN p(strlit "scratch_release")[Var Local mark_key] ->QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st/\clock s<clock st/\
FLOOKUP(globals s)YXR=FLOOKUP(globals st)YXR/\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call(vs&Args&Lookup&Clock)M.
destruct(YbLl root start Root C p s Site)as(live&Q&Life).
destruct(Life(YbLm _ _ Q Call))as(st&sh0&tail&v&Capture&Early&Frame&Sp&V).
cbn[OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
rewrite(YP _ _ C _ _ Site)in Lookup.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(release_lookup ScratchMark)Lookup)as(m&Pair&Local&_).
change(FLOOKUP ls(strlit "m")=Some(ValWord w))in M;rewrite M in Local;injection Local as<-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem YbLo {F} root(start s:state 64 F)p b ls sh w hp fp sp:code start=Yh ->check_live false root=true ->reached root start p s ->YN p(strlit "scratch_release")[Var Local mark_key] ->QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->YaK s hp fp sp ->
(forall st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->clock s<clock st ->Y8 st) ->YazC fp w.
Proof.
intros C Check Path Here Enter M(_&Fp&_)Prior.
destruct(YbLn root start s p b ls sh w C Check Path Here Enter M)as(st&shape&tail&Site&Early&Frame&Scratch).
destruct(Prior _ _ _ Site Early)as(h&f&top& (_&F0&S) &_&_&_&Ord&End0&_&_&Align).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr"))in Frame.
rewrite Fp,F0 in Frame;injection Frame as ->;rewrite Scratch in S;injection S as<-;exact(conj Ord(conj End0 Align)).
Qed.
End Qx6.
Module QAE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Local Opaque guestAst Yh evaluate.
Import Qx5 QET QxW Qaf.
Definition YbLp(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.
Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yh.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLT root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(YaG observe Yl4)(functions guestAst)=true.
End Observers.
Import QbG QY.
End QAE.
Module QN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Local Opaque guestAst Yh evaluate.
Import Qx5 QET QxW Qaf QAE Qcv Qkr Qmn Qxw Q8s QaC QY.
Definition YbLq {F} (start limit:state 64 F)scratch frame:=exists p launch args,reached QG.entry_call start p launch/\YN p(strlit "start_child")args/\
clock limit<=clock launch/\Ya launch sk scratch/\Ya launch fk frame.
Lemma YbLr {F} (start limit:state 64 F)scratch frame:panSem.code start=Yh ->YbLq start limit scratch frame ->exists old,Yb6M start old/\clock limit<clock old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\
FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C(p&launch&args&Path&Here&Time&Sm&Fr);destruct(Yb6P start _ _ C Path)as(mode&Q&Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Qx5.checked]in Q.
- destruct o as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(Yb6Q _ _ Legal)as(-> &_).
destruct Ob as(old&sp&fp&Cap&T&S&P&W&V);unfold Ya in Sm,Fr,W,V.
rewrite Sm in W;injection W as<-;rewrite Fr in V;injection V as<-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End QN8.
Module QCO.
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
Import QcZ Qpz Qcc.
Lemma YbLs {F} key sh e q(s t:state 64 F)v:evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B& ->);exists x,u;auto. Qed.
Theorem YbLt {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yh ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yi guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
destruct(YbLs _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbLs _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLs _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YbLs _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbLs _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body';cbn[evaluate_body]in Body'.
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
rewrite Skip in Body';change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body';cbn iota in Body';rewrite(evaluate_eqn panLang.Skip)in Body'.
apply(YaXY _ _ _ entry _ _ _ P)in Body'.
set(pstate:=set_global(strlit "ev") (ValWord parent)entry)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YEC pstate rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6E st last _ Code Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QCO.
Module QDm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv QCO Qpz QcZ Qbt QbX Qrx.
Definition YbLu {F} (start s:state 64 F)rec:=exists scratch frame,Yj s rec 48=panSem.Word scratch/\Yj s rec 56=panSem.Word frame/\YbLq start s scratch frame.
Lemma YbLv {F} (start s t:state 64 F)rec:YbLu start s rec ->clock t<=clock s ->Yj t rec 48=Yj s rec 48 ->Yj t rec 56=Yj s rec 56 ->YbLu start t rec.
Proof.
intros(scratch&frame&A&B&p&launch&args&Site&Here&Time&Words)Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End QDm.
Module QhU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak.
Definition YkZ:exp 64:=Cmp Equal(Ya9(strlit "cur_cont")16)(panLang.Const(n2w 0)).
Definition YbLw(e:exp 64):=match e with|Cmp Equal(panLang.Load One(Op Add[Var Global k;panLang.Const i]))(panLang.Const z)=>bool_decide(k=strlit "cur_cont" /\i=n2w 16/\z=n2w 0)
|_=>false end.
Lemma YbLx e:YbLw e=true ->e=YkZ.
Proof. unfold YbLw;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H as(-> & -> & ->);reflexivity. Qed.
Definition YbLy f:=bool_decide(f=strlit "finish_child").
Definition YbLz mode f:=negb(YbLy f)||mode.
Fixpoint guard_check mode(p:prog 64):=match p with|Dec k sh e q=>(negb(Yb5k k sh e)||mode) &&guard_check mode q|Seq a b=>guard_check false a&&guard_check false b|If e a b=>guard_check false a&&guard_check(YbLw e)b|While _ q=>guard_check false q|DecCall _ _ f _ q=>YbLz mode f&&guard_check false q|panLang.Call h f _=>YbLz mode f&&match h with Some(_,Some(_,(_,q)))=>guard_check false q|_=>true end|_=>true end.
Definition YbM0(d:funname*(list(varname*shape)*(prog 64*shape))):=guard_check(YbLy(fst d))(fst(snd(snd d))).
Example kind_guard_program:forallb YbM0(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbM1 rows f ps b rt:FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->forallb YbM0 rows=true ->guard_check(YbLy f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Opaque guestAst.
Local Transparent Yh.
Lemma YbM2 {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->guard_check(YbLy f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YbM1(functions guestAst)f ps q rt D kind_guard_program).
Qed.
Local Opaque Yh.
End QhU.
Module Qja.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QLJ QaC QY Q8s QbB Qam Qcv Qak QhU.
Definition YbM3 {F} m(s:state 64 F):=m=true ->eval s YkZ=Some(ValWord(n2w 0)).
Lemma YbM4 {F} mode f ls(s:state 64 F):YbLz mode f=true ->YbM3 mode s ->YbM3(YbLy f)(set_locals ls(dec_clock s)).
Proof. unfold YbLz,YbM3;destruct(YbLy f),mode;cbn;congruence||auto. Qed.
Lemma YbM5 {F} (start:state 64 F)p s:code start=Yh ->reached QG.entry_call start p s ->exists mode,guard_check mode p=true/\YbM3 mode s.
Proof.
intros C Site;induction Site.
- exists false;split;[reflexivity|discriminate].
- destruct IHSite as(m&Q&Ob);pose proof(YP _ _ C _ _ Site)as Cs;destruct H;cbn[guard_check]in Q.
+exists m;apply andb_true_iff in Q;split;[tauto|exact Ob].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+apply andb_true_iff in Q as(A&B);destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists false;split;[exact A|discriminate].
*exists(YbLw g);split;[exact B|intro Yes;apply YbLx in Yes;subst g;apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;assumption].
+exists(YbLy f);split;[exact(YbM2 _ _ _ _ _ _ Cs H)|apply(YbM4 m);[apply andb_true_iff in Q;tauto|exact Ob]].
+exists(YbLy f);split;[exact(YbM2 _ _ _ _ _ _ Cs H)|apply(YbM4 m);[apply andb_true_iff in Q;tauto|exact Ob]].
+exists false;split;[exact Q|discriminate].
+exists false;split;[reflexivity||exact Q|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
+exists false;apply andb_true_iff in Q;split;[tauto|discriminate].
Qed.
Theorem YbM6 {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start finish_body s ->eval s YkZ=Some(ValWord(n2w 0)).
Proof.
intros C R;destruct(YbM5 _ _ _ C R)as([|] &Q&Obs);[exact(Obs eq_refl)|discriminate Q].
Qed.
Theorem YYr {F}(start s:state 64 F)rec:code start=Yh ->reached QG.entry_call start finish_body s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists kind,Yj s rec 16=panSem.Word kind/\kind<>n2w 0.
Proof.
intros C At Cur;pose proof(YbM6 _ _ C At)as G.
unfold YkZ in G;cbn[eval]in G.
destruct(eval s(Ya9(strlit "cur_cont")16))as[[[kind]| | ]|]eqn:L;try discriminate G.
exists kind;split;[exact(Yme _ _ _ _(YdC s _ rec 16 Cur)L)|intros ->;discriminate G].
Qed.
End Qja.
