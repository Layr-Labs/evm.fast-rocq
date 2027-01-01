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
Module QvY.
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
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qvp Qa90 Qa8y Qtr Qa95.
Lemma YbKz {F} (s t:state 64 F)node hp st pad:YbKg s node hp st pad ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YbKg t node hp st pad.
Proof.
intros(child&tag&len&K&Bounds&Ptr&Dom&Tag&Len&Below&As&Ap&Rs&Rp&St&Pad&Digest&C8&C16)D Same.
assert(Keep:forall a,YbKa node child a ->memory t a=memory s a)by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold YbKa;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold YbKa;cbn;auto);exact Tag|split;[rewrite Keep by(unfold YbKa;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem YbL0 {F} (s t:state 64 F)node hp:Y64 s node hp ->memaddrs t=memaddrs s ->be t=be s -> (forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y64 t node hp.
Proof.
intros[Leaf|(st&pad&S&P& [Ext|[Lo Br]])]D BE G Same.
- left;exact(YbIj s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(YbKz s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(YbKy s t node hp hp st pad Br D(N.le_refl _) (Same node Lo)Same)]]].
Qed.
End QvY.
Module Qws.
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
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qbt QkU.
Theorem YbL1 {F} (s t:state 64 F)hp fp sp pc ls rt value:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->lookup_code Yi(strlit "scratch_alloc")[ValWord(n2w 48)]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),t) ->let q:=Yp9(n2w 48)sp in value=ValWord q/\YaH t hp fp q/\YbD hp fp q/\ w2n q+48<=w2n sp/\memory t=memory s/\globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros M P O L Run q;destruct(Yed _ _ _ _ _ _ _ _ YAx L)as(n& [= <-] &Arg& ->).
assert(A:YZ(set_locals ls(dec_clock s)))by(exists hp,fp,sp;exact(conj P O)).
destruct(YaBg(set_locals ls(dec_clock s))t(n2w 48)value A(proj1 M)Arg Run)as(hh&ff&ss&P2&O2).
destruct(YzG(n2w 48) (set_locals ls(dec_clock s))t value(proj1 M)Arg Run)as(p&f&Sp&Fp&Above&Room& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in Sp;rewrite(proj2(proj2 P))in Sp;injection Sp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord f))in Fp;rewrite(proj1(proj2 P))in Fp;injection Fp as<-.
change(globals t=globals s|+ (strlit "scratch_ptr",ValWord q))in G.
assert(Pt:YaH t hp fp q).
{ unfold YaH;rewrite G,!FLOOKUP_UPDATE;destruct P as(H&Fp&Sp);auto. }
destruct P2 as(H&Fp&Sp);rewrite(proj1 Pt)in H;injection H as<-;rewrite(proj1(proj2 Pt))in Fp;injection Fp as<-;rewrite(proj2(proj2 Pt))in Sp;injection Sp as<-.
destruct O as(_&_&_&Order&_);exact(conj eq_refl(conj Pt(conj O2(conj(Room Order)(conj Mem G))))).
Qed.
End Qws.
Module Qwt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM.
Import combin.
Definition field_address key off:exp 64:=Op Add[Var Local key;panLang.Const off].
Inductive field_source:=field_literal(w:word64)|field_local(key:decname).
Definition YbL2 f:exp 64:=match f with field_literal w=>panLang.Const w|field_local k=>Var Local k end.
Definition field_value {F} (s:state 64 F)f:=match f with field_literal w=>Some(ValWord w)|field_local k=>FLOOKUP(locals s)k end.
Fixpoint constructor_tail key(fs:list(word64*field_source)):prog 64:=match fs with[]=>panLang.Return(Var Local key)|(off,f)::rest=>Seq(panLang.Store(field_address key off)(YbL2 f))(constructor_tail key rest)end.
Fixpoint YbL3 {F} (s:state 64 F)base(fs:list(word64*field_source)) (addr:word64) (old:word_lab 64):option(word_lab 64):=match fs with[]=>Some old|(off,f)::rest=>match field_value s f with|Some(Val v)=>YbL3 s base rest addr(if decide(addr=(base+off)%w)then v else old) |_=>None end end.
Lemma YbL4 {F} (s t:state 64 F)base fs addr old:locals s=locals t ->YbL3 s base fs addr old=YbL3 t base fs addr old.
Proof. intros L;induction fs as[|[off f]rest IH]in old|-*;[reflexivity|].
cbn[YbL3];assert(E:field_value s f=field_value t f)by(destruct f;cbn[field_value];congruence).
rewrite E;destruct(field_value t f)as[[]|];auto. Qed.
Lemma YbL5 {F} key fs(s t:state 64 F)base ret:Ya s key base -> (forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->forall a,YbL3 s base fs a(memory s a)=Some(memory t a).
Proof.
induction fs as[|[off f]rest IH]in s|-*;intros W Values Run a.
- cbn[constructor_tail]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite W in Run;destruct(_<=?_);[now injection Run as _<-|discriminate].
- destruct(Values off f(or_introl eq_refl))as(v&V).
change(evaluate(Seq(panLang.Store(field_address key off)(YbL2 f))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
assert(A:eval s(field_address key off)=Some(ValWord(base+off)%w))by(exact(Ybj s key base off W)).
assert(B:eval s(YbL2 f)=Some(Val v))by(destruct f;exact V).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(u:=st)in Run end.
cbn[YbL3];rewrite V;rewrite(YbL4 s u base rest a _ eq_refl).
assert(Update:memory u a=(if decide(a=(base+off)%w)then v else memory s a))by(unfold u;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence).
rewrite<-Update;eapply IH;[exact W|intros i g Member;apply(Values i g);right;exact Member|exact Run].
Qed.
End Qwt.
Module QwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM.
Import combin.
Import Qwt.
Theorem YbL6 {F} key fs(s t:state 64 F)base ret:Ya s key base ->(forall off f,In(off,f)fs ->exists v,field_value s f=Some(Val v)) ->evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->forall off f,In(off,f)fs ->memaddrs s(base+off)%w.
Proof.
induction fs as[|[i g]rest IH]in s|-*;intros W Values Run off f Member;[contradiction|].
destruct(Values i g(or_introl eq_refl))as(v&V).
assert(A:eval s(field_address key i)=Some(ValWord(base+i)%w))by(exact(Ybj s key base i W)).
assert(B:eval s(YbL2 g)=Some(Val v))by(destruct g;exact V).
change(evaluate(Seq(panLang.Store(field_address key i)(YbL2 g))(constructor_tail key rest),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _))in Run;cbn[evaluate_body]in Run;rewrite A,B in Run;cbn[ValWord flatten mem_stores]in Run.
unfold mem_store in Run;destruct(classical_dec _)as[Valid|];[|discriminate].
destruct Member as[Pair|Member];[injection Pair as<- <-;exact Valid|].
lazymatch type of Run with evaluate(_,?st)=_=>exact(IH st W(fun j h Inside=>Values j h(or_intror Inside))Run off f Member)end.
Qed.
End QwA.
Module Qbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ Qar Qbq.
Lemma Ya3 {F} p(s:state 64 F)q u:reached p s q u -> (p=q/\ s=u) \/exists a t,child_run p s a t/\ reached a t q u.
Proof.
induction 1;[left;auto|right;destruct IHreached as[(-> & ->)|(a&t&A&Tail)]].
- exists q,u;split;[assumption|constructor].
- exists a,t;split;[exact A|eapply reached_child;eassumption].
Qed.
Definition YbL7 {F} (p:prog 64) (s:state 64 F):=forall u,reached p s(Yh guestFn_state_init)u ->YZ u.
Definition Y9q {F} p:=forall s:state 64 F,mapped s ->YZ s ->YbL7 p s.
Definition excluded:=excludes_site YAA YmX.
Lemma YbL8 {F} p(s:state 64 F):code s=Yi ->excluded p=true ->YbL7 p s.
Proof.
intros C E u R;pose proof(YaR _ _ state_init_exclusions _ _ _ _ C E R)as Off;discriminate Off.
Qed.
Lemma YbL9 {F} p(s:state 64 F):YAA p=false -> (forall q u,child_run p s q u ->YbL7 q u) ->YbL7 p s.
Proof.
intros Off Step u R;destruct(Ya3 _ _ _ _ R)as[(-> & ->)|(a&b&A&B)].
- discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma YbLA {F} p:excluded p=true ->@Y9q F p.
Proof. intros Q s M _;apply YbL8;[exact(proj1 M)|exact Q]. Qed.
Lemma YbLB {F} k sh e p:@Y9q F p ->@Y9q F(Dec k sh e p).
Proof.
intros Path s M A;apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma YbLC {F} a b:YAA(Seq a b)=false -> @Y9q F a -> @Y9q F b -> (forall s t:state 64 F,mapped s ->YZ s ->evaluate(a,s)=(None,t) ->YZ t) -> @Y9q F(Seq a b).
Proof.
intros Off L R Keep s M A;apply YbL9;[exact Off|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YI;eassumption|eapply Keep;eassumption].
Qed.
Lemma YbLD {F} (s:state 64 F)f args pc ls rt:code s=Yi ->YmX f=true ->entry_call s f args pc ls rt ->YbL7 pc(set_locals ls(dec_clock s)).
Proof.
intros C Filt E;apply YbL8;[exact C|exact(YeI _ _ state_init_exclusions _ _ _ _ _ _ C E Filt)].
Qed.
Lemma YbLE {F} k sh f args p:YmX f=true -> @YaD0 F f -> @Y9q F p ->@Y9q F(DecCall k sh f args p).
Proof.
intros Off Keep Path s M A;apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst.
- eapply YbLD;[exact(proj1 M)|exact Off|eassumption].
- match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Cl);rewrite(proj1 M)in L end.
apply Path.
+match goal with E:evaluate(_,?entry)=_|- _=>exact(YI _ entry _ _ E M)end.
+match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
End Qbs.
Module QqN.
Import Base Classical.
Import string.
Import mlstring.
Import Qbq Q7G.
Definition YbLF:=map strlit[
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
Definition YbLG:=fold_left YrI YbLF YagA.
Lemma YbLH {F} : @YRi F YbLG.
Proof. exact(@YaD6 F _ _(@YagB F)). Qed.
End QqN.
Module QzR.
Import Base Classical.
Import string.
Import mlstring.
Import Qbq QqN QJD.
Definition YbLI:=map strlit["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition YA8:=fold_left Yag5 YbLI YbLG.
Lemma YK5 {F} : @YRi F YA8.
Proof. exact(@Yag7 F _ _(@YbLH F)). Qed.
Lemma YbLJ:forallb YA8 YbLI=true.
Proof. vm_compute;reflexivity. Qed.
End QzR.
Module Qmo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar QN QT QQ Qg2 QCH.
Definition YgO:=panLang.Call(Some(None,None)) (strlit "mem_init") [] :prog 64.
Definition YbLK:=match Ya1Z with Seq _ tail=>tail|other=>other end.
Lemma YbLL:FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yzy {F} (s t:state 64 F) :mapped s ->base_addr s=n2w sourceBase ->evaluate(YgO,s)=(None,t) ->YZ t.
Proof.
intros M Base E;unfold YgO in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;unfold lookup_code in E;rewrite YbLL in E;destruct(_&&_)%bool;[|discriminate E].
destruct(N.eqb(clock s)0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_mem_init,_))as[[exit|]u]eqn:B;[destruct exit|];try discriminate.
destruct(negb _);[discriminate|injection E as<-].
match type of B with evaluate(_,?start)=_=>exact(YaBe start _ _ Base B)end.
Qed.
End Qmo.
Module QmQ.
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
Import Qag QcB Qmo QT QaM QaY.
Definition YWF(f:funname):bool:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Definition YbLM key:=List.forallb(entry_ok key YWF)(functions guestAst).
Example checked_scratch_keys:YbLM(strlit "keccak_st") &&YbLM(strlit "keccak_pad")=true.
Proof. vm_compute;reflexivity. Qed.
Definition YGs:=match Yh guestFn_main with Seq _(Seq _(Seq _ p))=>p|_=>Skip end.
Example checked_main_suffix:keeps_key(strlit "keccak_st")YWF YGs&&keeps_key(strlit "keccak_pad")YWF YGs=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbLN {F} (s u:state 64 F)st pad frontier p:code s=Yi ->Yb5 s st pad frontier ->reached YGs s p u ->Yb5 u st pad frontier.
Proof.
intros C(S&P&Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
destruct(proj1(Bool.andb_true_iff _ _)checked_main_suffix)as(Qs&Qp).
pose proof(proj2(Yaf _ _ Cs YGs s p u C Qs R))as L.
pose proof(proj2(Yaf _ _ Cp YGs s p u C Qp R))as M.
unfold Yb5;rewrite L,M;auto.
Qed.
Definition YnI:=discard "sha256_init"[].
Definition Yn3:=discard "keccak_init"[].
Example main_scratch_prefix:Yh guestFn_main=Seq YgO(Seq YnI(Seq Yn3 YGs)).
Proof. reflexivity. Qed.
End QmQ.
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
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QcB Qmo Qad QQ QT QaM QaB Qak QaA QmQ Qgh QaQ Qbe.
Local Opaque evaluate Yi.
Lemma YbLO {F} (s a:state 64 F):code s=Yi ->evaluate(YgO,s)=(None,a) ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord(base_addr s)).
Proof.
intros C E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YbLL L)as ->.
unfold Yh in B;cbn[guestFn_mem_init body]in B.
do 3(rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B;rewrite(evaluate_eqn(Assign _ _ _))in B;cbn[evaluate_body eval]in B;match type of B with context[if ?c then _ else _]=>destruct c end;[|discriminate B]).
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;destruct(_<=?_)in B;[injection B as _<-|discriminate B].
cbn[empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbLP {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YnI,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yac(Yac hp(n2w 64))(n2w 128))).
Proof.
intros C Hp Hi E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaG(Ymm(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaG(Ymm(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ytu entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yac hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(YmR b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
cbn[set_locals empty_locals globals];rewrite G2,!FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YcZ:word 64:=n2w 2701132160.
Definition YcY:word 64:=n2w 2701132360.
Definition YG:word 64:=n2w 2701132496.
Theorem YbLQ {F} (s a b c:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(YgO,s)=(None,a) ->evaluate(YnI,a)=(None,b) ->evaluate(Yn3,b)=(None,c) ->forall p u,reached YGs c p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mem Sha Sponge p u Path.
pose proof(YI _ _ _ _ Mem M)as Ma.
pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbLO s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(YbLP a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YbP _ _ _ _ _ Sponge Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn L)as ->.
destruct(YbJO(set_locals ls(dec_clock b))z _ rv(proj1 Mb)Hb ltac:(vm_compute;discriminate)B)as(Layout&Rest).
refine(YbLN _ _ _ _ _ _(proj1 Mc)_ Path).
exact Layout.
Qed.
End Qan.
Module Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar QN QT QQ Qg2.
Import QjN QzR QkL Qsg.
Local Opaque Yi evaluate.
Lemma YbLR {F} (s t:state 64 F) :mapped s ->YZ s ->evaluate(Yf4,s)=(None,t) ->YZ t.
Proof.
intros M A E;unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- destruct(negb _);[discriminate|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate].
exact(YK5(strlit "decode_host_input")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)_ _ M A B).
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_&&_)%bool;[|discriminate].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Lemma Yaa {F} ds(s t:state 64 F) :evaluate_decls s ds=Some t ->base_addr t=base_addr s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
End Qaw.
Module Qa96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT Qbq Qaf Qbs Q7G Qa5 Qk5.
Lemma YbLS {F} a b:YAA(Seq a b)=false ->@Y9q F a ->excluded b=true ->@Y9q F(Seq a b).
Proof.
intros Off Left Right s M A;apply YbL9;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YbL8;[exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma YbLT {F}:@Y9q F(Yh guestFn_state_init).
Proof.
intros s M A u R;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(p&t&Step&Tail)];[exact A|].
assert(C:code t=Yi)by(rewrite(YlT _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)).
refine(YbL8 p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque Yi evaluate Yh.
Lemma YbLU {F} kind f args ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@Y9q F body -> (match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true -> @Y9q F(panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
- eapply YbL8;[rewrite(YlT _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent Yh.
Theorem YbLV {F}:@Y9q F(Yh guestFn_run_attempt).
Proof.
unfold Yh;cbn[guestFn_run_attempt body].
repeat first[apply YbLB|eapply YbLE;[reflexivity|first[apply YagE|apply YagG|apply YagF]|] |eapply YbLS;[reflexivity| |vm_compute;reflexivity] |eapply YbLC;[reflexivity|apply YbLA;vm_compute;reflexivity| |intros st fin M A E;eapply(YwS YagA YagB _ _ st fin None M A E Logic.I);reflexivity] |eapply YbLU;[exact(proj1 attempt_decls)|exact(@YbLT F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End Qa96.
Module Qa97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QT Qa96 Qbs Qa02.
Example attempt_unary:Ya2x "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=unfold Yh;cbn[fn body];repeat apply YbLB;eapply YbLS;[reflexivity| |reflexivity];eapply YbLU;[exact decl|exact path|reflexivity].
Theorem YbLW {F}:@Y9q F(Yh guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as(D1&D2&D3&D4&D5&D6&D7&D8).
assert(P1:@Y9q F(Yh guestFn_attempt_l1))by(wrapper_path guestFn_attempt_l1 attempt_unary(@YbLV F)).
assert(P2:@Y9q F(Yh guestFn_attempt_l2))by(wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@Y9q F(Yh guestFn_attempt_l3))by(wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@Y9q F(Yh guestFn_attempt_l4))by(wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@Y9q F(Yh guestFn_attempt_l5))by(wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@Y9q F(Yh guestFn_attempt_l6))by(wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@Y9q F(Yh guestFn_attempt_l7))by(wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End Qa97.
Module QcW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QN QT QQ Qar Qbq Qaf Qbs Q7G.
Import Parameters SourceSemantics.
Import Qaw Qa97 Qa02 Qva Qmo QzR QG.
Local Opaque Yi evaluate Yh.
Lemma YbLX {F} k sh f args p ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@Y9q F body ->excluded p=true -> @Y9q F(DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
- exact(YbL8 _ _(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))Tail).
Qed.
Definition Ypq:=match YpZ with Seq _ b=>b|_=>Skip end.
Lemma YbLY {F}:@Y9q F Ypq.
Proof.
destruct wrapper_declarations as(_&_&_&_&_&_&_&D).
unfold Ypq,YpZ;cbn[guestFn_main body].
repeat first[apply YbLB|eapply YbLX;[exact D|exact(@YbLW F)|reflexivity] |eapply YbLE;[reflexivity|apply Yag8|] |eapply YbLC;[reflexivity|apply YbLA;vm_compute;reflexivity| |first[apply YbLR|intros st fin M A E;refine(YwS YA8 YK5 _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma YbLZ {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YbL7 YpZ s.
Proof.
intros M Base;change YpZ with(Seq YgO Ypq);apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply YbL8;[exact(proj1 M)|reflexivity].
- apply YbLY;[eapply YI;eassumption|eapply Yzy;eassumption].
Qed.
Theorem YbLa {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YbL7 QG.entry_call s.
Proof.
intros M Base;apply YbL9;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
exact(YbLZ(set_locals ls(dec_clock s))M Base).
Qed.
Import panProps.
Import Qah.
Local Transparent Yi.
Local Opaque guestAst.
Lemma YbLb input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->forall st,reached QG.entry_call(set_clock k s0)(Yh guestFn_state_init)st ->YZ st.
Proof.
intros D;apply(YbLa(set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)].
- exact(Qaw.Yaa _ _ _ D).
Qed.
End QcW.
Module Qlc.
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
Import Qci.
Import Parameters.
Import Qce QaI Qaq Qav.
Definition heap_observer(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") || (bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) || (bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")) |Call _ f _=>bool_decide(f=strlit "heap_release") |_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yb2X).
Example observer_table:forallb(YaD heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f Yb2X ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YXK root start lower.
Let Valid p(s:state 64 F):=Yg8 p=true/\(lower<=clock s ->YgZ s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma YbLc p s q u:reached root start p s ->Yg8 p=true ->child_run p s q u ->Yb2d lower q u.
Proof.
intros Site Pure Edge;destruct(Yb2z p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YxZ root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yb30 root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma YbLd p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower<=clock u ->YgZ u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBG _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbLc _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbLc _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbLc _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbLc _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YbLe:YgZ start ->Yg8 root=true ->forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->YgZ s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(Yb2z _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbLd _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeI heap_observer writer_family observer_table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+right;exact(Yy5 heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaR heap_observer writer_family observer_table p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
End Qlc.
Module Qf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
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
Import QaM Qwt QcW QbH.
Definition Ykd f:=bool_decide(f=strlit "mem_init").
Example post_init_marks:check_marks[]Ypq=true.
Proof. vm_compute;reflexivity. Qed.
End Qf7.
Module QhB.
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
Import QaM Qwt Qav Qbs Qmo QG QcW QbH Qlc QaI Qci Qce.
Theorem YbLf {F} root(start:state 64 F):code start=Yi ->base_addr start=n2w sourceBase ->YgZ start ->Yg8 root=true ->check_marks[]root=true ->forall p s,reached root start p s ->heap_observer p=true ->YgZ s.
Proof.
intros C B Init Pure Checked;assert(Releases:YXK root start 0).
{ apply(Yb2p root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(YbLe root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(YbLe root start 0 C B Releases Init Pure p s Path Mark(N.le_0_l _)).
Qed.
Import SourceSemantics.
Import Qf7.
Example init_excludes_heap_observer:forallb(YaD heap_observer Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:Yg8 Ypq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbLg {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->heap_observer p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR heap_observer Ykd init_excludes_heap_observer YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);apply(YbLf Ypq a(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)) (eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))))post_init_heap_frame post_init_marks p u More Mark)end.
Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem Yxd {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YXK QG.entry_call s 0.
Proof.
intros M Base;apply(Yb2o QG.entry_call s 0(proj1 M)eq_refl).
intros k sh tail st Visit Earlier;exact(YbLg s st(DecCall k sh(strlit "heap_mark")[]tail)M Base eq_refl Visit).
Qed.
End QhB.
Module Qwg.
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
Import Qag Qce QuK.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition Y1y lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->Yb2c r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition YbLh lower p(s:state 64 F):=forall q u,child_run p s q u ->Y1y lower q u.
Definition YbLi p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma YbLj kind key v(s:state 64 F):(forall k,List.In k keys ->YazT k(Some(kind,key))=true) ->valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees(globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem YbLk lower kind f args(s:state 64 F):YbLi(Call kind f args) ->YbLh lower(Call kind f args)s ->Y1y lower(Call kind f args)s.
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
apply YbLj;[|exact(Child I ltac:(destruct k;exact Lower)Range)].
intros x In;specialize(Q x In);change((true&& (YazT x(Some(k,key)) &&match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true)in Q.
apply andb_true_iff in Q as[_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as<- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:H in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem YbLl lower key shape f args q(s:state 64 F):YbLh lower(DecCall key shape f args q)s ->Y1y lower(DecCall key shape f args q)s.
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
Lemma YbLm lower p(s:state 64 F):code s=Yi -> (forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->Y1y lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(Yao _ _(Yb2j k) (p,s)C(Safe k In)_ _ E).
Qed.
Theorem YbLn lower p(s:state 64 F):code s=Yi ->YbLi p ->YbLh lower p s ->Y1y lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply YbLm;[exact C|intros k H;exact(Q k H)]|apply YbLk;assumption|apply YbLl;exact Children].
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
End Qwg.
Module Qa98.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import QwL Qbt Qar Qvd Qag QN.
Open Scope N_scope.
Local Opaque Yi evaluate Yazd YZ Yazl.
Definition YbLo {a} (r:option(panSem.result a)):=match r with|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem YbLp {F} f vs pc ls sh(s t:state 64 F)r:List.In f Yazd ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->base_addr s=n2w sourceBase ->YZ s ->Yazl f(set_locals ls s) ->evaluate(pc,set_locals ls s)=(r,t) ->YbLo r ->YZ t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as[[| | | |val|tag x|ev]|];cbn[YbLo]in Res;try exact(False_rect _ Res).
- exact(@Yazm F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yazf(set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition YbLq p:=forall k,List.In k YKZ ->keeps_key k(fun _=>true)p=true.
Lemma YbLr:forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))Yazd)(Yb2u k))YKZ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbLs(names keys:list mlstring) (writers:mlstring->list mlstring):forallb(fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))names)(writers k))keys=true ->forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k)in T;[|exact K].
apply forallb_forall with(x:=f)in T;[|exact W].
apply existsb_exists in T as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma YbLt k f:List.In k YKZ ->List.In f(Yb2u k) ->List.In f Yazd.
Proof. exact(YbLs Yazd YKZ Yb2u YbLr k f). Qed.
Local Opaque Yb2u YKZ.
Theorem YbLu f ps p rt:FLOOKUP Yi f=Some(ps,(p,rt)) ->List.In f Yazd \/YbLq p.
Proof.
intros L;destruct(classic(List.In f Yazd))as[In|Outside];[left;exact In|right].
intros k K;destruct(Yb2v k f ps p rt L)as[W|OK];[exfalso;exact(Outside(YbLt k f K W))|exact OK].
Qed.
End Qa98.
Module QmR.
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
Import Qag.
Import Parameters.
Import Qwg Qaq Qsb Qa98 Qar Qbt QwL.
Definition YbLv(g:fmap mlstring(panSem.v 64)):=exists hp fp sp, (FLOOKUP g(strlit "heap_ptr")=Some(ValWord hp) /\ FLOOKUP g(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP g(strlit "scratch_ptr")=Some(ValWord sp)) /\YbD hp fp sp.
Lemma YbLw g h:(forall k,List.In k YKZ ->FLOOKUP h k=FLOOKUP g k) ->YbLv g ->YbLv h.
Proof.
intros Eq(hp&fp&sp& (H&F&S) &Order);exists hp,fp,sp;split;[|exact Order].
rewrite !Eq by(cbn[YKZ List.map List.In];auto);auto.
Qed.
Definition YrL:=YbLi YKZ.
Definition YbLx {F} p(s:state 64 F)q u:=exists f args ls sh,List.In f Yazd/\YJ p f args/\QJ.entry_call s f args q ls sh/\u=set_locals ls(dec_clock s).
Definition YbLy f:=match FLOOKUP Yi f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb YbLy Yazd=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YbLz {F} p(s:state 64 F)q f args ls sh:YJ p f args ->QJ.entry_call s f args q ls sh ->code s=Yi ->YrL q \/YbLx p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
destruct(Qa98.YbLu _ _ _ _ D)as[W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
Qed.
Lemma YbM0 {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->YrL p ->YrL q \/YbLx p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q].
all:try solve[left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;tauto|left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply YbLz;[split;reflexivity|exact H|exact C].
- eapply YbLz;[split;reflexivity|exact H|exact C].
- left;intros k In;specialize(Q k In);cbn[keeps_key]in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Definition YbM1 {F} root(start:state 64 F):=forall p s f args b ls sh,reached root start p s ->YJ p f args ->QJ.entry_call s f args b ls sh ->YZ s ->Yazl f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbM1 root start.
End Post.
End QmR.
Module QiZ.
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
Import Qav Qlc QmR QwL Qar.
Definition Ynx f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yazd).
Lemma YbM2 f:List.In f Yazd ->Ynx f=true.
Proof. intro In;unfold Ynx;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbM1 root start.
Let Valid p(s:state 64 F):=YrL p/\YZ s.
Let Closed p:=excludes_site heap_observer Ynx p=true.
End Reach.
End QiZ.
Module QwG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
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
Import QaM Qwt QcW Qlc QmR QiZ QCF Quj QwL.
Lemma YbM3:YrL Ypq.
Proof.
intros key In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End QwG.
Module QAR.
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
Import Qaq Qar Qbt QmR Qlc QiZ Qav.
Local Opaque Yi guestAst evaluate.
Definition YbM4 {F} root(start:state 64 F)lower:=forall p s f args b ls sh,reached root start p s ->YJ p f args ->QJ.entry_call s f args b ls sh ->lower<=clock s ->YZ s ->Yazl f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbM4 root start lower.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbM4 root start lower.
Let Valid p(s:state 64 F):=YrL p/\(lower<=clock s ->YZ s).
Let Closed p:=excludes_site heap_observer Ynx p=true.
End Reach.
End QAR.
Module QnH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import Quj QPP Qag Qk0.
Definition mark_key:=strlit "mark".
Definition YbM5 f(args:list(exp 64))k:=bool_decide(f=strlit "scratch_mark") &&bool_decide(k=mark_key) &&match args with[]=>true|_=>false end.
Definition YbM6 f:=bool_decide(f=strlit "_decode_witness_node_mpt").
Definition YbM7(args:list(exp 64)):=match args with[Var Local k]=>bool_decide(k=mark_key)|_=>false end.
Definition YbM8 live f args:=(negb(bool_decide(f=strlit "scratch_release") &&YbM7 args) ||live) && (negb(YbM6 f) ||(live&&match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)).
Definition YbM9 p:=Yhb mark_key p&&keeps_key Y1x Yb6g p.
Definition YbMA k:=negb(bool_decide(k=mark_key)).
Definition YbMB live k f args:=YbM5 f args k|| (live&&YbMA k&&Yb6g f).
Fixpoint check_live live(p:prog 64):bool:=match p with|Seq a b=>check_live live a&&check_live(live&&YbM9 a)b|If _ a b=>check_live live a&&check_live live b|While _ b=>check_live(live&&YbM9 b)b|Dec k _ _ b=>check_live(live&&YbMA k)b|DecCall k _ f args b=>YbM8 live f args&&check_live(YbMB live k f args)b|panLang.Call(Some(_,Some(_, (k,b))))f args=>YbM8 live f args&&check_live(live&&YbMA k&&Yb6g f)b|panLang.Call _ f args=>YbM8 live f args|_=>true end.
Definition YbMC(d:funname*(list(varname*shape)*(prog 64*shape))):=check_live(YbM6(fst d))(fst(snd(snd d))).
Example guest_live_mark_checked:forallb YbMC(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QnH.
Module Qa99.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import QaN.
Import asm.
Import Quj Qtb QPR QPP QG Qag Qk0 QnH.
Section Capture.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YbMD(s:state 64 F):=exists st sh q v,reached root start(DecCall mark_key sh(strlit "scratch_mark")[]q)st/\clock s<clock st/\ FLOOKUP(globals s)Y1x=FLOOKUP(globals st)Y1x/\ FLOOKUP(globals st)(strlit "scratch_ptr")=Some v/\FLOOKUP(locals s)mark_key=Some v.
Definition YbME live s:=live=true ->YbMD s.
Lemma YbMF(s t:state 64 F):clock t<=clock s ->FLOOKUP(globals t)Y1x=FLOOKUP(globals s)Y1x ->FLOOKUP(locals t)mark_key=FLOOKUP(locals s)mark_key ->YbMD s ->YbMD t.
Proof.
intros C G L(st&sh&q&v&Site&Early&Frame&Scratch&V).
exists st,sh,q,v;rewrite G,L;split;[exact Site|split;[lia|auto]].
Qed.
Lemma YbMG(s t:state 64 F)k v:YbMA k=true ->clock t<=clock s ->FLOOKUP(globals t)Y1x=FLOOKUP(globals s)Y1x ->YbMD s ->YbMD(set_var k v(set_locals(locals s)t)).
Proof.
intros Dif C G;apply(YbMF s);[exact C|exact G|].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|N];[|reflexivity].
unfold YbMA in Dif;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Dif;discriminate.
Qed.
Lemma YbMH p(s t:state 64 F)live r:code s=Yi ->YbME live s ->evaluate(p,s)=(r,t) ->resumes r ->YbME(live&&YbM9 p)t.
Proof.
intros C Life Run Ok H;apply andb_true_iff in H as[Live Both];apply andb_true_iff in Both as[Local Frame].
exact(YbMF s t(evaluate_clock _ _ _ _ Run)(Yb6h _ _ _ _ C Frame Run) (Yl4 mark_key _ Local _ _ _ Run Ok)(Life Live)).
Qed.
Local Opaque Yi evaluate.
Lemma YbMI(s u:state 64 F)f args b ls rt res:code s=Yi ->QJ.entry_call s f args b ls rt ->Yb6g f=true ->evaluate(b,set_locals ls(dec_clock s))=(res,u) ->FLOOKUP(globals u)Y1x=FLOOKUP(globals s)Y1x.
Proof.
intros C Enter Pure Run;pose proof(YCw _ _ closed_frame_ptr _ _ _ _ _ _ C Enter Pure)as B.
exact(Yb6h b(set_locals ls(dec_clock s))u res C B Run).
Qed.
Lemma YbMJ k sh f args q(s u:state 64 F)b ls rt val live:code s=Yi ->reached root start(DecCall k sh f args q)s ->YbME live s ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->YbME(YbMB live k f args)(set_var k val(set_locals(locals s)u)).
Proof.
intros C Site Life Enter Run Q;pose proof(evaluate_clock _ _ _ _ Run)as Spent;change(clock u<=clock s-1)in Spent.
unfold YbMB in Q;apply orb_true_iff in Q as[Capture|Pass].
- unfold YbM5 in Capture;apply andb_true_iff in Capture as[Pair A];apply andb_true_iff in Pair as[Fn Key].
apply bool_decide_spec in Fn,Key;subst f k;destruct args;[|discriminate A].
pose proof(Yb3J ScratchMark _[]_ _ _ s u val eq_refl eq_refl C Enter Run)as Mark.
pose proof Enter as(vs&A0&L0&Tick).
exists s,sh,q,val;split;[exact Site|split;[change(clock u<clock s);lia|split]].
+exact(YbMI s u(strlit "scratch_mark") []b ls rt _ C Enter eq_refl Run).
+split;[exact Mark|cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- apply andb_true_iff in Pass as[Both Pure];apply andb_true_iff in Both as[On Dif].
exact(YbMG s u k val Dif ltac:(lia)(YbMI s u f args b ls rt _ C Enter Pure Run)(Life On)).
Qed.
End Capture.
End Qa99.
Module Qa9A.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import Quj QPP QG Qk0 QnH Qa99.
Local Opaque guestAst.
Lemma YbMK {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->check_live(YbM6 f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_live_mark_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Section Path.
Context {F:Type} (root:prog 64) (start:state 64 F).
Let Life:=YbME root start.
Lemma YbML(s:state 64 F)f args b ls sh live:code s=Yi ->QJ.entry_call s f args b ls sh ->YbM8 live f args=true ->Life live s ->Life(YbM6 f)(set_locals ls(dec_clock s)).
Proof.
intros C Enter Check Old Fwd;unfold YbM8 in Check;rewrite Fwd in Check;apply andb_true_iff in Check as[_ Q].
change((live&&match args with[_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)%bool=true)in Q.
apply andb_true_iff in Q as[On Q];destruct args as[|x[|y[|z[|e[|a xs]]]]];try discriminate Q.
destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;rewrite Q in Enter.
unfold YbM6 in Fwd;apply bool_decide_spec in Fwd;subst f.
destruct(Yb3L s x y z(Var Local mark_key)b ls sh Enter C)as(v&Eval&M).
apply(YbMF root start s);[cbn[clock set_locals dec_clock set_clock];lia|reflexivity| |exact(Old On)].
change(FLOOKUP ls mark_key=FLOOKUP(locals s)mark_key);change(FLOOKUP(locals s)mark_key=Some v)in Eval;rewrite Eval;exact M.
all:try(destruct e;try destruct v;discriminate Q).
Qed.
Variable Checked:check_live false root=true.
Variable Code:code start=Yi.
Theorem YbMM p s:reached root start p s ->exists live,check_live live p=true/\ Life live s.
Proof.
intro Site;induction Site.
- exists false;split;[exact Checked|discriminate].
- destruct IHSite as(live&Q&Lives);pose proof(YN _ _ Code _ _ Site)as C.
destruct H;cbn[check_live]in Q.
+exists(live&&YbMA x);split;[exact Q|intro Hk;apply andb_true_iff in Hk as[On Dif];exact(YbMG root start s s x val Dif(N.le_refl _)eq_refl(Lives On))].
+exists live;apply andb_true_iff in Q;tauto.
+exists(live&&YbM9 p);apply andb_true_iff in Q;split;[tauto|exact(YbMH root start p s u live None C Lives H I)].
+exists live;apply andb_true_iff in Q;destruct(negb _);tauto.
+exists(YbM6 f);split;[exact(YbMK s _ _ _ _ _ C H)|].
eapply(YbML s f args body ls rt live C H);[|exact Lives].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
+exists(YbM6 f);split;[exact(YbMK s _ _ _ _ _ C H)|apply andb_true_iff in Q as[QC _];exact(YbML s f args body ls rt live C H QC Lives)].
+exists(live&&YbM9 p);split;[exact Q|intro On].
apply andb_true_iff in On as[On _];apply(YbMF root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+exists(live&&YbM9 p);split.
*cbn[check_live];rewrite<-Bool.andb_assoc,Bool.andb_diag;exact Q.
*apply(YbMH root start p(dec_clock s)u live r C);[intro On|exact H2|destruct H3 as[->| ->];exact I].
apply(YbMF root start s);[cbn[clock dec_clock set_clock];lia|reflexivity|reflexivity|exact(Lives On)].
+exists(live&&YbMA key&&Yb6g f);apply andb_true_iff in Q;split;[tauto|].
intro Pass;apply andb_true_iff in Pass as[Pair Pure];apply andb_true_iff in Pair as[On Dif].
pose proof(evaluate_clock _ _ _ _ H0)as Time;change(clock u<=clock s-1)in Time.
exact(YbMG root start s u key exn Dif ltac:(lia)(YbMI s u f args body ls rt _ C H Pure H0)(Lives On)).
+exists(YbMB live key f args);apply andb_true_iff in Q;split;[tauto|eapply(YbMJ root start);eassumption].
Qed.
End Path.
End Qa9A.
Module QBW.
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
Import asm.
Import Quj QPP QG Qk0 QnH QuI Qa9A Qaq Qar Qk8.
Local Opaque Yi guestAst evaluate.
Lemma YbMN p live:check_live live p=true ->YJ p(strlit "scratch_release")[Var Local mark_key] ->live=true.
Proof.
destruct p;cbn[YJ];try contradiction;intros Q[-> ->];cbn[check_live]in Q.
- assert(K:YbM8 live(strlit "scratch_release")[Var Local mark_key]=true).
{ destruct o as[[dst[[tag[key h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto. }
change((live&&true)%bool=true)in K;apply andb_true_iff in K;tauto.
- apply andb_true_iff in Q as[K _];change((live&&true)%bool=true)in K;apply andb_true_iff in K;tauto.
Qed.
Lemma YbMO {F} root(start s:state 64 F)p b ls sh w:code start=Yi ->check_live false root=true ->reached root start p s ->YJ p(strlit "scratch_release")[Var Local mark_key] ->QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->exists st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st/\clock s<clock st/\ FLOOKUP(globals s)Y1x=FLOOKUP(globals st)Y1x/\FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord w).
Proof.
intros C Root Site Call(vs&Args&Lookup&Clock)M.
destruct(YbMM root start Root C p s Site)as(live&Q&Life).
destruct(Life(YbMN _ _ Q Call))as(st&sh0&tail&v&Capture&Early&Frame&Sp&V).
cbn[OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
rewrite(YN _ _ C _ _ Site)in Lookup.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(release_lookup ScratchMark)Lookup)as(m&Pair&Local&_).
change(FLOOKUP ls(strlit "m")=Some(ValWord w))in M;rewrite M in Local;injection Local as<-.
injection Pair as ->;exists st,sh0,tail;auto.
Qed.
Theorem YbMP {F} root(start s:state 64 F)p b ls sh w hp fp sp:code start=Yi ->check_live false root=true ->reached root start p s ->YJ p(strlit "scratch_release")[Var Local mark_key] ->QJ.entry_call s(strlit "scratch_release")[Var Local mark_key]b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->YaH s hp fp sp -> (forall st shape tail,reached root start(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->clock s<clock st ->YZ st) ->Yazg fp w.
Proof.
intros C Check Path Here Enter M(_&Fp&_)Prior.
destruct(YbMO root start s p b ls sh w C Check Path Here Enter M)as(st&shape&tail&Site&Early&Frame&Scratch).
destruct(Prior _ _ _ Site Early)as(h&f&top& (_&F0&S) &_&_&_&Ord&End0&_&_&Align).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr"))in Frame.
rewrite Fp,F0 in Frame;injection Frame as ->;rewrite Scratch in S;injection S as<-;exact(conj Ord(conj End0 Align)).
Qed.
End QBW.
Module QDy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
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
Import QaM Qwt Qav Qlc QiZ QCF Quj QAR.
Local Opaque guestAst Yi evaluate.
Import QCu.
Definition YbMQ(p:prog 64):=match p with DecCall k sh f args _=>is_mark k sh f args sk(strlit "scratch_mark")|_=>false end.
Section Observers.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbM4 root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(YaD observe Ynx)(functions guestAst)=true.
End Observers.
End QDy.
Module QSl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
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
Import QaM Qwt QG Qlc Qaq QiZ QCF Quj QAR.
Local Opaque guestAst Yi evaluate.
Import QCu QIs Qcs Qow Q8G.
Definition YbMR {F} (start limit:state 64 F)scratch frame:=exists p launch args,reached QG.entry_call start p launch/\YJ p(strlit "start_child")args/\ clock limit<=clock launch/\Ya launch sk scratch/\Ya launch fk frame.
Lemma YbMS {F} (start limit:state 64 F)scratch frame:panSem.code start=Yi ->YbMR start limit scratch frame ->exists old,Yb6r start old/\clock limit<clock old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord scratch) /\ FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord frame).
Proof.
intros C(p&launch&args&Path&Here&Time&Sm&Fr);destruct(Yb6u start _ _ C Path)as(mode&Q&Ob).
assert(Legal:admissible mode(strlit "start_child")args=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[QCu.checked]in Q.
- destruct o as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto. }
destruct(Yb6v _ _ Legal)as(-> &_).
destruct Ob as(old&sp&fp&Cap&T&S&P&W&V);unfold Ya in Sm,Fr,W,V.
rewrite Sm in W;injection W as<-;rewrite Fr in V;injection V as<-;exists old;split;[exact Cap|split;[lia|auto]].
Qed.
End QSl.
Module QF7.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QtL Qcu.
Lemma YbMT {F} key sh e q(s t:state 64 F)v:evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B& ->);exists x,u;auto. Qed.
Theorem YbMU {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
destruct(YbMT _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbMT _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbMT _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YbMT _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbMT _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body';cbn[evaluate_body]in Body'.
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
rewrite Skip in Body';change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body';cbn iota in Body';rewrite(evaluate_eqn panLang.Skip)in Body'.
apply(YaXQ _ _ _ entry _ _ _ P)in Body'.
set(pstate:=set_global(strlit "ev") (ValWord parent)entry)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YGJ pstate rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6j st last _ Code Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QF7.
Module QGD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import QSl Qcs QF7 QtL.
Definition YbMV {F} (start s:state 64 F)rec:=exists scratch frame,Yl s rec 48=panSem.Word scratch/\Yl s rec 56=panSem.Word frame/\YbMR start s scratch frame.
Lemma YbMW {F} (start s t:state 64 F)rec:YbMV start s rec ->clock t<=clock s ->Yl t rec 48=Yl s rec 48 ->Yl t rec 56=Yl s rec 56 ->YbMV start t rec.
Proof.
intros(scratch&frame&A&B&p&launch&args&Site&Here&Time&Words)Before S M.
exists scratch,frame;split;[congruence|split;[congruence|exists p,launch,args;split;[exact Site|split;[exact Here|split;[lia|exact Words]]]]].
Qed.
End QGD.
Module QfD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj Q8G QbX Qcs Qam.
Definition Yl5:exp 64:=Cmp Equal(Ybc(strlit "cur_cont")16)(panLang.Const(n2w 0)).
Definition YbMX(e:exp 64):=match e with|Cmp Equal(panLang.Load One(Op Add[Var Global k;panLang.Const i]))(panLang.Const z)=>bool_decide(k=strlit "cur_cont" /\i=n2w 16/\z=n2w 0) |_=>false end.
Lemma YbMY e:YbMX e=true ->e=Yl5.
Proof. unfold YbMX;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H as(-> & -> & ->);reflexivity. Qed.
Definition YbMZ f:=bool_decide(f=strlit "finish_child").
Definition YbMa mode f:=negb(YbMZ f)||mode.
Fixpoint guard_check mode(p:prog 64):=match p with|Dec k sh e q=>(negb(Yb6F k sh e)||mode) &&guard_check mode q|Seq a b=>guard_check false a&&guard_check false b|If e a b=>guard_check false a&&guard_check(YbMX e)b|While _ q=>guard_check false q|DecCall _ _ f _ q=>YbMa mode f&&guard_check false q|panLang.Call h f _=>YbMa mode f&&match h with Some(_,Some(_,(_,q)))=>guard_check false q|_=>true end|_=>true end.
Definition YbMb(d:funname*(list(varname*shape)*(prog 64*shape))):=guard_check(YbMZ(fst d))(fst(snd(snd d))).
Example kind_guard_program:forallb YbMb(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbMc rows f ps b rt:FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->forallb YbMb rows=true ->guard_check(YbMZ f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Opaque guestAst.
Local Transparent Yi.
Lemma YbMd {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->guard_check(YbMZ f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YbMc(functions guestAst)f ps q rt D kind_guard_program).
Qed.
Local Opaque Yi.
End QfD.
