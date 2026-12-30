From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0019 ProofBatch0001 ProofBatch0007 ProofBatch0082 ProofBatch0154 ProofBatch0010 ProofBatch0014 ProofBatch0017 ProofBatch0025 ProofBatch0005 ProofBatch0042 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0040 ProofBatch0067 ProofBatch0119 ProofBatch0045 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0023 ProofBatch0046 ProofBatch0034 ProofBatch0039 ProofBatch0063 ProofBatch0061 ProofBatch0022 ProofBatch0013 ProofBatch0021 ProofBatch0018 ProofBatch0060 ProofBatch0056 ProofBatch0066 ProofBatch0065 ProofBatch0053 ProofBatch0054 ProofBatch0012 ProofBatch0026 ProofBatch0037 ProofBatch0058 ProofBatch0024 ProofBatch0080 ProofBatch0095 ProofBatch0036 ProofBatch0091 ProofBatch0011 ProofBatch0059 ProofBatch0030 ProofBatch0009 ProofBatch0027 ProofBatch0028 ProofBatch0008 ProofBatch0029 ProofBatch0120 ProofBatch0125 ProofBatch0078 ProofBatch0076 ProofBatch0051 ProofBatch0047 ProofBatch0020 ProofBatch0074 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0126 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0068 ProofBatch0070 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0052 ProofBatch0073 ProofBatch0140 ProofBatch0118 ProofBatch0142 ProofBatch0087 ProofBatch0132 ProofBatch0141 ProofBatch0130 ProofBatch0127 ProofBatch0144 ProofBatch0148 ProofBatch0146 ProofBatch0150 ProofBatch0151 ProofBatch0081 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0106 ProofBatch0055 ProofBatch0077 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0088 ProofBatch0057 ProofBatch0038 ProofBatch0032 ProofBatch0050 ProofBatch0093 ProofBatch0064 ProofBatch0079 ProofBatch0105 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0131 ProofBatch0089 ProofBatch0071 ProofBatch0083 ProofBatch0015 ProofBatch0124 ProofBatch0096 ProofBatch0102 ProofBatch0098 ProofBatch0092 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0135 ProofBatch0123 ProofBatch0099 ProofBatch0084 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0121 ProofBatch0031 ProofBatch0033 ProofBatch0122 ProofBatch0128 ProofBatch0136 ProofBatch0094 ProofBatch0147 ProofBatch0145 ProofBatch0149 ProofBatch0153.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Lia ZArith Relations List.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Sorting Require Permutation.
Module QXa.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QtT QaO QJ QVC QbM Qgt QjJ Qw6.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition YkXC(w:word 64):Prop:=2701131776<=w2n w<33806089704.
Definition YHM d:=31104957928/d+1.
Lemma record_room base d n:0<d ->d<=2^62 ->(forall j,j<=n ->YkXC(base+n2w(j*d))%w) ->n<YHM d.
Proof.
intros Pos Small Room.
assert(H0:2701131776<=w2n base<33806089704).
{ rewrite<-(proj1 WORD_ADD_0 base);exact(Room 0 ltac:(lia)). }
assert(At:forall m:nat,N.of_nat m<=n ->w2n base+N.of_nat m*d<33806089704).
{ induction m as[|m IH];intro Le;[change(N.of_nat 0)with 0;lia|].
specialize(IH ltac:(lia)). pose proof(proj2(Room _ Le))as Top.
rewrite<-(n2w_w2n base),word_add_n2w,w2n_n2w,N.mod_small in Top;[exact Top|].
rewrite Nat2N.inj_succ. change(dimword 64)with 18446744073709551616.
change(2^62)with 4611686018427387904 in Small;nia. }
specialize(At(N.to_nat n)ltac:(lia));rewrite N2Nat.id in At.
unfold YHM;assert(n<=31104957928/d);[apply N.div_le_lower_bound;lia|lia].
Qed.
 
Section Readers.
Context {F:Type}.
Definition reads(n:option N)f:Prop:=forall(s:state 64 F)a rest body ls sh v t,mapped s ->lookup_code Yh f(ValWord a::rest)=Some(body,(ls,sh)) ->(match n with None=>True|Some k=>rest=[ValWord(n2w k)]end) ->evaluate(body,set_locals ls s)=(Some(panSem.Return v),t) ->YkXC a.
Lemma YkXD w:ordinaryDomain(byte_align w) ->YkXC w.
Proof. exact(Ya23 w). Qed.
Lemma byte_read m d b(c:word 64)x:d=ordinaryDomain ->mem_load_byte m d b c=Some x ->ordinaryDomain(byte_align c).
Proof. intros ->L;unfold mem_load_byte in L;destruct(m _);destruct(classical_dec _)as[D|];[exact D|discriminate L]. Qed.
Lemma YkXE f ps body sh(vs:list(panSem.v 64))p ls rt:FLOOKUP Yh f=Some(ps,(body,sh)) ->lookup_code Yh f vs=Some(p,(ls,rt)) ->p=body/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. unfold lookup_code;intros ->;destruct(_&&_)%bool;[intros[= <- <- _];auto|discriminate]. Qed.
 
Lemma head_reads n f k sh args q(s t:state 64 F)r a:reads n f ->mapped s ->
(exists x more,args=x::more/\eval s x=Some(ValWord a) /\match n with None=>True|Some m=>more=[panLang.Const(n2w m)]end) ->evaluate(DecCall k sh f args q,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->YkXC a.
Proof.
intros R M(x&more& -> &Ex&Lit)E Good;destruct(dcall_ret _ _ _ _ _ _ _ _ E Good)as(b&ls&rt&v&u&z& (vs&Args&Look&_) &Run&_).
cbn[extra.OPT_MMAP]in Args;rewrite Ex in Args;destruct(extra.OPT_MMAP(eval s)more)as[ws|]eqn:W;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in Look;refine(R(dec_clock s)a ws b ls rt v u M Look _ Run).
destruct n as[m|];[|exact Logic.I];subst more;cbn in W;injection W as<-;reflexivity.
Qed.
Ltac enter Look tab:=lazymatch type of Look with lookup_code _ ?f _=Some(?p,(?ls,_))=>let D:=fresh "D" in assert(D:FLOOKUP Yh f=Some tab)by(vm_compute;reflexivity);destruct(YkXE _ _ _ _ _ _ _ _ D Look)as(-> & ->);clear D end.
Lemma YkXF:reads(Some 16) (strlit "is_zero_bytes").
Proof.
intros s a rest body ls sh v t M Look ->E.
enter Look([(strlit "p",One);(strlit "n",One)],(Yi guestFn_is_zero_bytes,One)).
change(Yi guestFn_is_zero_bytes)with((Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While(Cmp asm.Lower(Var Local(strlit "i")) (Var Local(strlit "n")))
(Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[Var Local(strlit "p");Var Local(strlit "i")])) (panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))) (panLang.Return(panLang.Const(n2w 1))))):prog 64)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;change(eval _(panLang.Const(n2w 0)))with(Some(ValWord(n2w 0:word 64)))in E;cbn iota beta in E.
match type of E with context[bool_decide ?P]=>assert(V:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite V in E;clear V end;cbn iota beta in E.
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>set(s1:=st)in E end.
destruct(evaluate(Seq _ _,s1))as[r1 t1]eqn:E1;injection E as ->_;rename E1 into E.
assert(Np:FLOOKUP(locals s1) (strlit "p")=Some(ValWord a))by reflexivity.
assert(Nn:FLOOKUP(locals s1) (strlit "n")=Some(ValWord(n2w 16)))by reflexivity.
assert(Ni:FLOOKUP(locals s1) (strlit "i")=Some(ValWord(n2w 0)))by reflexivity.
assert(M1:memaddrs s1=ordinaryDomain)by exact(proj2 M).
clearbody s1.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
cbn[eval]in E;rewrite Ni,Nn in E.
unfold ValWord in E;cbn beta iota in E.
assert(W:word_cmp asm.Lower(n2w 0:word 64) (n2w 16)=true)by(vm_compute;reflexivity);rewrite W in E.
destruct(bool_decide _)eqn:Z in E;[apply bool_decide_spec in Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z|];cbn[negb]in E.
destruct(clock s1=?0)in E;[discriminate E|].
rewrite(evaluate_eqn(Seq(If _ _ _)_))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
cbn[eval extra.OPT_MMAP]in E.
change(FLOOKUP(locals(dec_clock s1)) (strlit "p"))with(FLOOKUP(locals s1) (strlit "p"))in E.
change(FLOOKUP(locals(dec_clock s1)) (strlit "i"))with(FLOOKUP(locals s1) (strlit "i"))in E.
rewrite Np,Ni in E;cbn in E.
destruct(mem_load_byte _ _ _ _)as[b|]eqn:Rd in E;[|discriminate E].
apply YkXD.
rewrite !(proj1 WORD_ADD_0)in Rd;exact(byte_read _ _ _ _ _ M1 Rd).
Qed.
Definition good(r:option(panSem.result 64)):=r<>Some panSem.Error.
Lemma dec_run k sh e q(s t:state 64 F)r:evaluate(Dec k sh e q,s)=(r,t) ->good r ->exists v u,eval s e=Some v/\evaluate(q,set_var k v s)=(r,u).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- _;destruct(G eq_refl)].
destruct(bool_decide _)in E;[|injection E as<- _;destruct(G eq_refl)].
destruct(evaluate(q,_))as[r1 u]eqn:R;injection E as<- _;exists v,u;auto.
Qed.
Lemma seq_run p q(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) ->good r ->(exists r1,good r1/\evaluate(p,s)=(r1,t) /\r1=r/\r1<>None) \/exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[x|]u]eqn:R;[injection E as<- <-;left;exists(Some x);repeat split;[exact G|discriminate]|right;exists u;auto].
Qed.
Lemma if_run e p q(s t:state 64 F)r:evaluate(If e p q,s)=(r,t) ->good r ->exists w,eval s e=Some(ValWord w) /\evaluate(if bool_decide(w=n2w 0)then q else p,s)=(r,t).
Proof.
intros E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try solve[injection E as<- _;destruct(G eq_refl)].
exists w;split;[reflexivity|];destruct(bool_decide _);exact E.
Qed.
Lemma while_run e p(s t:state 64 F)r w:evaluate(While e p,s)=(r,t) ->good r ->r<>Some TimeOut ->eval s e=Some(ValWord w) ->w<>n2w 0 ->exists u r1,evaluate(p,dec_clock s)=(r1,u) /\good r1.
Proof.
intros E G Nt V Nz;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E;unfold ValWord in E;cbn beta iota in E.
destruct(bool_decide _)eqn:Z in E;[apply bool_decide_spec in Z;contradiction|];cbn[negb]in E.
destruct(clock s=?0)in E;[injection E as<- _;destruct(Nt eq_refl)|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,_))as[r1 u]eqn:R;exists u,r1;split;[reflexivity|intros ->].
injection E as<- _;destruct(G eq_refl).
Qed.
 
Definition YkXG:prog 64:=ltac:(let b:=eval cbv[Yi guestFn_u256_from_be body]in(Yi guestFn_u256_from_be)in match b with Seq ?a _=>exact a end).
Definition be_bytes:prog 64:=ltac:(let b:=eval cbv[Yi guestFn_u256_from_be body]in(Yi guestFn_u256_from_be)in match b with Seq _ ?a=>exact a end).
Definition YkXH:prog 64:=ltac:(let b:=eval unfold YkXG in YkXG in match b with If _ ?a _=>exact a end).
Lemma YkXI(s t:state 64 F)r a:evaluate(YkXH,s)=(r,t) ->good r ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->memaddrs s=ordinaryDomain ->YkXC a.
Proof.
unfold YkXH;intros E G P M;apply dec_run in E as(v&u&V&_);[|exact G].
cbn[eval]in V;rewrite P in V;cbn in V;unfold panSem.mem_load_byte in V.
destruct(classical_dec _)as[D|]in V;[|discriminate V];rewrite M in D;destruct(YkOM _ D);unfold YkXC;lia.
Qed.
Definition YkXJ:prog 64*prog 64:=ltac:(let b:=eval unfold be_bytes in be_bytes in match b with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq ?a ?q)))))=>exact(a,q)end).
Definition YkXK:exp 64:=ltac:(let b:=eval unfold YkXJ in YkXJ in match b with(While ?a _,_)=>exact a end).
Definition YkXL:prog 64:=ltac:(let b:=eval unfold YkXJ in YkXJ in match b with(While _ ?a,_)=>exact a end).
Lemma YkXM:n2w 1<>(n2w 0:word 64).
Proof. intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z. Qed.
Lemma YkXN(s t:state 64 F)r a:evaluate(YkXL,s)=(r,t) ->good r ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->FLOOKUP(locals s) (strlit "i")=Some(ValWord(n2w 0)) ->memaddrs s=ordinaryDomain ->YkXC a.
Proof.
unfold YkXL;intros E G P I M;apply dec_run in E as(v1&u&_&E);[|exact G];apply dec_run in E as(v2&u2&V&_);[|exact G].
cbn[eval extra.OPT_MMAP]in V.
change(FLOOKUP(locals(set_var(strlit "pos")v1 s)) (strlit "p"))with(FLOOKUP(locals s|+ (strlit "pos",v1)) (strlit "p"))in V.
change(FLOOKUP(locals(set_var(strlit "pos")v1 s)) (strlit "i"))with(FLOOKUP(locals s|+ (strlit "pos",v1)) (strlit "i"))in V.
rewrite !FLOOKUP_UPDATE in V;destruct(decide _)as[Q|_]in V;[discriminate Q|];destruct(decide _)as[Q|_]in V;[discriminate Q|].
rewrite P,I in V;cbn in V;destruct(mem_load_byte _ _ _ _)as[b|]eqn:Rd in V;[|discriminate V].
apply YkXD;rewrite !(proj1 WORD_ADD_0)in Rd;exact(byte_read _ _ _ _ _ M Rd).
Qed.
Lemma YkXO(s t:state 64 F)r a:evaluate(fst YkXJ,s)=(r,t) ->good r ->r<>Some TimeOut ->FLOOKUP(locals s) (strlit "p")=Some(ValWord a) ->FLOOKUP(locals s) (strlit "n")=Some(ValWord(n2w 32)) ->FLOOKUP(locals s) (strlit "i")=Some(ValWord(n2w 0)) ->memaddrs s=ordinaryDomain ->YkXC a.
Proof.
change(fst YkXJ)with(While YkXK YkXL);intros E G T P N I M.
destruct(while_run _ _ _ _ _(n2w 1)E G T)as(u&r2&E2&G2).
{ unfold YkXK;cbn[eval];rewrite N,I;reflexivity. }
{ exact YkXM. }
exact(YkXN(dec_clock s)_ _ _ E2 G2 P I M).
Qed.
Lemma YkXP:reads(Some 32) (strlit "u256_from_be").
Proof.
intros s a rest body ls sh v t M Look ->E.
enter Look([(strlit "p",One);(strlit "n",One)],(Yi guestFn_u256_from_be,Comb[One;One;One;One])).
set(s0:=set_locals _ s)in E.
assert(Np:FLOOKUP(locals s0) (strlit "p")=Some(ValWord a))by reflexivity.
assert(Nn:FLOOKUP(locals s0) (strlit "n")=Some(ValWord(n2w 32)))by reflexivity.
assert(M0:memaddrs s0=ordinaryDomain)by exact(proj2 M).
clearbody s0.
change(Yi guestFn_u256_from_be)with(Seq YkXG be_bytes)in E.
apply seq_run in E as[(r1&G1&E1& -> &N1)|(u&E1&E2)];[| |discriminate].
- unfold YkXG in E1;apply if_run in E1 as(w&_&E1);[|exact G1];destruct(bool_decide _)in E1.
{ rewrite evaluate_eqn in E1;cbn in E1;congruence. }
exact(YkXI _ _ _ _ E1 G1 Np M0).
- unfold YkXG in E1;apply if_run in E1 as(w&_&E1);[|discriminate];destruct(bool_decide _)in E1.
2:exact(YkXI _ _ _ _ E1 ltac:(discriminate)Np M0).
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;injection E1 as<-.
unfold be_bytes in E2;do 5(apply dec_run in E2 as(? & ? &V&E2);[cbn in V;injection V as<-|discriminate]).
apply seq_run in E2 as E3;[|discriminate].
assert(X:exists r1 u1,good r1/\r1<>Some TimeOut/\evaluate(fst(YkXJ),set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "l3")(ValWord(n2w 0))(set_var(strlit "l2")(ValWord(n2w 0))(set_var(strlit "l1")(ValWord(n2w 0))(set_var(strlit "l0")(ValWord(n2w 0))s0)))))=(r1,u1)).
{ destruct E3 as[(r1&G1&E3& -> &N1)|(u&E3&_)];[|exists None,u;split;[discriminate|split;[discriminate|exact E3]]].
eexists _,_;split;[exact G1|split;[discriminate|exact E3]]. }
clear E2 E3;destruct X as(r1&u1&G1&T1&E1).
exact(YkXO _ _ _ _ E1 G1 T1 Np Nn eq_refl M0).
Qed.
Lemma YkXQ:reads None(strlit "bn254_parse_g1").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "out",One)],(Yi guestFn_bn254_parse_g1,One)).
refine(head_reads(Some 32)_ _ _ _ _ _ _ _ a YkXP(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|reflexivity]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkXR:reads None(strlit "bls_fp_decode64").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "p",One);(strlit "out",One)],(Yi guestFn_bls_fp_decode64,One)).
refine(head_reads(Some 16)_ _ _ _ _ _ _ _ a YkXF(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|reflexivity]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkXS:reads None(strlit "g1_decode").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "r",One)],(Yi guestFn_g1_decode,One)).
refine(head_reads None _ _ _ _ _ _ _ _ a YkXR(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Lemma YkXT:reads None(strlit "g2_decode").
Proof.
intros s a rest body ls sh v t M Look _ E.
enter Look([(strlit "data",One);(strlit "r",One)],(Yi guestFn_g2_decode,One)).
refine(head_reads None _ _ _ _ _ _ _ _ a YkXR(M:mapped(set_locals _ s))_ E(or_intror(ex_intro _ v eq_refl))).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval set_locals locals map fst ZIP];destruct rest as[|w[|]];reflexivity.
Qed.
Definition reader(f:mlstring):bool:=List.existsb(YgP f) [strlit "g1_decode";strlit "g2_decode";strlit "bn254_parse_g1"].
Lemma YkXU f:reader f=true ->reads None f.
Proof.
unfold reader;cbn[List.existsb];intro H;repeat(apply orb_true_iff in H as[H|H]).
all:try discriminate H;lazymatch type of H with YgP _ ?h=true=>assert(f=h)as ->by(destruct(Yey f h);[assumption|discriminate H])end;first[exact YkXS||exact YkXT||exact YkXQ].
Qed.
End Readers.
End QXa.
Module QUZ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QXa QcB Qqd.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Lemma YkXV(b j0:word 64)j w:(b+(j0+n2w j)*n2w w)%w=(b+j0*n2w w+n2w(j*w))%w.
Proof.
rewrite<-(n2w_w2n b),<-(n2w_w2n j0),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia.
Qed.
Lemma YkXW(j0:word 64)v:(j0+n2w(v+1))%w=(j0+n2w v+n2w 1)%w.
Proof. rewrite<-(n2w_w2n j0),!word_add_n2w;f_equal;lia. Qed.
Section Records.
Context {F:Type}.
Variable c:cmp.
Variable x:exp 64.
Variable i data dk:mlstring.
Variable w:N.
Variable sh:shape.
Variable k:mlstring.
Variable ksh:shape.
Variable f:mlstring.
Variable rest:list(exp 64).
Variable q:prog 64.
Let address:exp 64:=Op asm.Add[Var Local data;Panop Mul[Var Local i;panLang.Const(n2w w)]].
Let body:prog 64:=Dec dk sh address(DecCall k ksh f(Var Local dk::rest)q).
Let g:exp 64:=Cmp c(Var Local i)x.
Hypothesis Rd:@reader f=true.
Hypothesis Fixed:framed data body=true.
Hypothesis Step:framed_stride i body=Some 1.
Hypothesis Pos:0<w.
Hypothesis Small:w<=2^62.
Variable price:N.
Hypothesis Pay:@Yci F YI body price.
Lemma YkXX(s u:state 64 F)a j:mapped s ->FLOOKUP(locals s)data=a ->Ya s i j ->evaluate(body,s)=(None,u) ->exists b,a=Some(ValWord b) /\YkXC(b+j*n2w w)%w.
Proof.
intros M D I E;unfold body in E;apply dec_run in E as(v&u1&V&E);[|discriminate].
unfold address in V;cbn[eval extra.OPT_MMAP]in V;unfold Ya in I;rewrite D,I in V.
destruct a as[[[b]|?|? ?]|];cbn in V;try discriminate V;injection V as V;exists b;split;[reflexivity|].
refine(head_reads None f k ksh(Var Local dk::rest)q _ _ None _(YkXU f Rd) (M:mapped(set_var dk v s))_ E(or_introl eq_refl)).
do 2 eexists;split;[reflexivity|split;[|exact Logic.I]].
cbn[eval];change(FLOOKUP(locals(set_var dk v s))dk)with(FLOOKUP(locals s|+ (dk,v))dk);rewrite FLOOKUP_UPDATE.
destruct(decide(dk=dk));[|congruence];rewrite<-V,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YkXY:=YI(While g body)+(YI(While g body)+price)*(YHM w+1).
Theorem record_loop:YHM w<dimword 64 ->@Yci F YI(While g body)YkXY.
Proof.
intros Cap s r t n M E Nt W;unfold YkXY.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite Q in W;injection W as<-;lia. }
set(a:=FLOOKUP(locals s)data).
set(near:=fun j:N=>exists b,a=Some(ValWord b) /\YkXC(b+(j0+n2w j)*n2w w)%w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YHM w).
{ intros m All;destruct(All 0 ltac:(lia))as(b&A&_).
refine(record_room(b+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(b' &A' &B);rewrite A in A';injection A' as<-.
replace(b+j0*n2w w+n2w(j*w))%w with(b+(j0+n2w j)*n2w w)%w;[exact B|].
exact(YkXV b j0 j w). }
set(inv:=fun(st:state 64 F)(m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YHM w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)data=a/\m=YHM w+1-v).
refine(Ynt YI g body inv price _(YHM w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[reflexivity|lia]]]]]. }
intros st m z res u(v&Idx&Le&Done&Map&Dt& ->)Test NZ Fuel Run OK.
split;[intros k0 K0;exact(Pay(dec_clock st)_ _ _ Map Run OK K0)|].
pose proof(Yarx _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v)by exact(YkXX(dec_clock st)u a _ Map Dt Idx Run).
assert(Lt:v<YHM w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YHM w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkXW;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YQ _ _ _ _ Run Map)|split;[|reflexivity]].
rewrite<-Dt;exact(Ybi _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
Qed.
End Records.
 
Lemma YkXZ a b:YgP a b=true ->a=b.
Proof. destruct(Yey a b);[auto|discriminate]. Qed.
Definition YkXa(w:word 64):=if w2n w=?0 then None else if w2n w<=?2^62 then Some(w2n w)else None.
Definition YkXb(e:exp 64) (p:prog 64):option(mlstring*mlstring*N):=match e with|Cmp _(Var Local i)_=>match p with|Dec dk _(Op asm.Add[Var Local data;Panop Mul[Var Local i';panLang.Const w]]) (DecCall _ _ f(Var Local dk'::_)_)=>if andb(andb(YgP i i') (YgP dk dk')) (andb(reader f) (framed data p))then
match framed_stride i p with Some 1=>match YkXa w with Some n=>Some(i,data,n)|None=>None end|_=>None end else None|_=>None end|_=>None end.
Definition YkXc(price:prog 64 ->option N)e p:option N:=match YkXb e p with None=>None|Some(_,_,w)=>match price p with None=>None|Some n=>if YHM w<?dimword 64 then Some(YI(While e p)+(YI(While e p)+n)*(YHM w+1))else None end end.
Theorem YkXd {F} price e p n:(forall q k,price q=Some k ->@Yci F YI q k) ->YkXc price e p=Some n ->
@Yci F YI(While e p)n.
Proof.
intros Pay Q;unfold YkXc in Q;destruct(YkXb e p)as[[[i data]w]|]eqn:Sh;[|discriminate Q].
destruct(price p)as[k|]eqn:Pk;[|discriminate Q];destruct(N.ltb_spec(YHM w) (dimword 64))as[Cap|];[|discriminate Q];injection Q as<-.
unfold YkXb in Sh.
repeat match type of Sh with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sh end.
match type of Sh with(if ?b then _ else _)=_=>destruct b eqn:Ok;[|discriminate Sh]end.
match type of Sh with match framed_stride ?a ?b with _=>_ end=_=>destruct(framed_stride a b)as[[|[]]|]eqn:Step;try discriminate Sh end.
destruct(YkXa _)as[n0|]eqn:Bw;[|discriminate Sh];injection Sh as -> -> ->.
apply andb_true_iff in Ok as[Ok1 Ok2];apply andb_true_iff in Ok1 as[N1 N2],Ok2 as[Rd Fx].
apply YkXZ in N1,N2;subst.
unfold YkXa in Bw;destruct(N.eqb_spec(w2n w0)0);[discriminate Bw|];destruct(N.leb_spec(w2n w0) (2^62))as[Sm|];[|discriminate Bw];injection Bw as<-.
pose proof(Pay _ _ Pk)as Py;clear Pay Pk;pose proof(n2w_w2n w0)as Nw;set(n1:=w2n w0)in*;clearbody n1;subst w0.
match goal with|- Yci _(While(Cmp ?c(Var Local ?i) ?x) (Dec ?dk ?sh _(DecCall ?kn ?ksh ?f(_::?rest) ?q)))_=>refine(record_loop c x i data dk n1 sh kn ksh f rest q Rd Fx Step ltac:(lia)Sm _ Py Cap)end.
Qed.
 
Definition record_body m T n p l:=price(known m T) (fun e q=>match YkXc(fun b=>option_map rc(body_price m T n b[]))e q with Some k=>Some k|None=>loop_price m e q end)n p l.
Definition YkXe m n(T:list row) (a:mlstring*list rng):list row:=match FLOOKUP Yh(fst a)with None=>T|Some(ps,(p,_))=>match record_body m T n p(List.combine(List.map fst ps) (snd a))with None=>T|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length(snd a)))then(fst a,(snd a,(rc o,match rr o with Some r=>r|None=>top end)))::T else T end end.
Section Rows.
Variable F:Type.
Lemma YkXf m T n:@Ydt F(YaW m) ->List.Forall(row_fine F)T ->loops_ok(fun e q=>match YkXc(fun b=>option_map rc(body_price m T n b[]))e q with Some k=>Some k|None=>loop_price m e q end)F.
Proof.
intros Env All e q k Q;destruct(YkXc _ e q)as[k0|]eqn:R;[injection Q as ->|exact(loop_ok F m Env e q k Q)].
refine(YkXd _ e q k _ R);intros p k1 P s r t j M E Nt W.
destruct(body_price m T n p[])as[o|]eqn:B;[injection P as<-|discriminate P].
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s[]o M(knows_none F s)B r t j E Nt W)).
Qed.
Lemma YkXg m n T a:@Ydt F(YaW m) ->List.Forall(row_fine F)T ->List.Forall(row_fine F) (YkXe m n T a).
Proof.
intros Env All;destruct a as[f args];unfold YkXe;cbn[fst snd];destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|exact All].
destruct(record_body _ _ _ _ _)as[o|]eqn:B;[|exact All];destruct(andb _ _)eqn:Ok;[|exact All];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F m T Env All) (YkXf m T n Env All)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(a& -> &Ra);exact Ra].
Qed.
End Rows.
End QUZ.
Module QdJP.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaHX QbM Qqd Qg5 QRN QYL QaEj QdP Qo8 QjJ QUZ QaC.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Section Cells.
Context {F:Type}.
Variable x base key:mlstring.
Variable c w:N.
Variable vk:varkind.
Variable g:exp 64.
Variable q:prog 64.
Let address:exp 64:=Op Add[Var Local base;panLang.Const(n2w c);Panop Mul[Var Local key;panLang.Const(n2w w)]].
Let body:prog 64:=Seq(Assign vk x(panLang.Load One address))q.
Hypothesis Base:nested_stride base body=Some 0.
Hypothesis Step:nested_stride key body=Some 1.
Hypothesis Small:0<w<=32.
Variable price:N.
Hypothesis Pay:@Yci F YI body price.
Definition cell_word(p i:word 64):=(p+(n2w c+i*n2w w))%w.
Lemma YkXh(s:state 64 F)p i:Ya s base p ->Ya s key i ->eval s address=Some(ValWord(cell_word p i)).
Proof.
intros P I;unfold address,cell_word;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+(n2w c+(i*n2w w+n2w 0)))%w)=Some(ValWord(p+(n2w c+i*n2w w))%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YkXi(s:state 64 F)v:eval s address=Some v ->exists p i,Ya s base p/\Ya s key i/\v=ValWord(cell_word p i).
Proof.
unfold address;cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(locals s)base)as[[[p]|fs|nm fs]|]eqn:P,(FLOOKUP(locals s)key)as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+(n2w c+(i*n2w w+n2w 0)))%w)=Some v)in H;injection H as<-.
exists p,i;split;[exact P|split;[exact I|unfold cell_word;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma YkXj p i:cell_word p(i+n2w 1)%w=(cell_word p i+n2w w)%w.
Proof. unfold cell_word;rewrite<-(n2w_w2n p),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. Qed.
Lemma cell_read(s t:state 64 F)r:evaluate(body,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7H false address)=Some v.
Proof.
intros E Active;unfold body in E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;cbn[Ya7H].
destruct(eval s(panLang.Load One address))as[v|];[eauto|destruct Active as[->| ->];discriminate E].
Qed.
Definition YkXk(s:state 64 F):=match eval s address with Some(panSem.Val(Word a))=>Ywv a w|_=>0 end.
Theorem cell_loop:let cost:=YI(While g body)in @Yci F YI(While g body) (cost+(cost+price)*Yjt w).
Proof.
intros cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+YkXk st).
assert(bound:h<=cost+(cost+price)*rank s).
{ eapply(Ynt YI g body(fun st k=>mapped st/\k=rank st)price);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(Pay(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:assert(Rd:exists val,eval(dec_clock st)(Ya7H false address)=Some val)by(refine(cell_read(dec_clock st)u _ B _);auto).
all:destruct Rd as(val&V);destruct(Y7U _ _(dec_clock st)_(proj2 Map)V)as(a&A&inside).
all:destruct(YkXi _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhO _ _ _ Step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhO _ _ _ Base(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhO _ _ _ Step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|reflexivity]].
unfold rank,YkXk;rewrite(YkXh _ _ _ p' i'),YkXj.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption.
}
unfold rank,YkXk in bound;eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yjt;destruct(eval s _)as[[[a]|fs|nm fs]|];try lia.
unfold Ywv;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Cells.
 
Definition YkXl(p:prog 64):option(mlstring*mlstring*N*N):=match p with|Seq(Assign _ _(panLang.Load One(Op Add[Var Local base;panLang.Const c;Panop Mul[Var Local key;panLang.Const w]])))_=>if andb(0<?w2n w)(w2n w<=?32)then match nested_stride base p,nested_stride key p with Some 0,Some 1=>Some(base,key,w2n c,w2n w)|_,_=>None end else None|_=>None end.
Definition YkXm(price:prog 64->option N)e p:option N:=match YkXl p with None=>None|Some(_,_,_,w)=>match price p with None=>None|Some n=>Some(YI(While e p)+(YI(While e p)+n)*Yjt w)end end.
Lemma YkXn {F} price e p n:(forall q k,price q=Some k ->@Yci F YI q k) ->YkXm price e p=Some n ->
@Yci F YI(While e p)n.
Proof.
intros Pay Q;unfold YkXm in Q;destruct(YkXl p)as[[[[base key]c]w]|]eqn:Sh;[|discriminate Q].
destruct(price p)as[k|]eqn:Pk;[|discriminate Q];injection Q as<-;pose proof(Pay _ _ Pk)as Py;clear Pay Pk.
unfold YkXl in Sh.
repeat match type of Sh with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sh end.
match type of Sh with(if ?b then _ else _)=_=>destruct b eqn:Ok;[|discriminate Sh]end.
match type of Sh with match ?a with _=>_ end=_=>destruct a as[[|?]|]eqn:Bs;try discriminate Sh end.
match type of Sh with match ?a with _=>_ end=_=>destruct a as[[|[]]|]eqn:St;try discriminate Sh end.
injection Sh as -> -> <- <-;apply andb_true_iff in Ok as[Ok1 Ok2];apply N.ltb_lt in Ok1;apply N.leb_le in Ok2.
match type of Py with Yci _(Seq(Assign ?vk ?x(panLang.Load One(Op Add[_;panLang.Const ?c0;Panop Mul[_;panLang.Const ?w0]]))) ?q)_=>pose proof(@cell_loop F x base key(w2n c0) (w2n w0)vk e q)as L;rewrite !n2w_w2n in L end.
exact(L Bs St(conj Ok1 Ok2)k Py).
Qed.
Definition YkXo(m:Yos)e q:=match YkXm(fun b=>option_map rc(body_price m[]400 b[]))e q with Some k=>Some k|None=>loop_price m e q end.
Definition cell_body m p:=match price(known m[]) (YkXo m)400 p[]with Some o=>Some(rc o)|None=>None end.
Lemma YkXp F m:@Ydt F(YaW m) ->loops_ok(YkXo m)F.
Proof.
intros Env e q k Q;unfold YkXo in Q;destruct(YkXm _ e q)as[k0|]eqn:R;[injection Q as ->|exact(loop_ok F m Env e q k Q)].
refine(YkXn _ e q k _ R);intros p k1 P s r t j M E Nt W.
destruct(body_price m[]400 p[])as[o|]eqn:B;[injection P as<-|discriminate P].
exact(proj1(price_sound _ _ 400 F(known_ok F m[]Env(List.Forall_nil _)) (loop_ok F m Env)p s[]o M(knows_none F s)B r t j E Nt W)).
Qed.
Theorem YkXq F m p n:@Ydt F(YaW m) ->cell_body m p=Some n ->@Yci F YI p n.
Proof.
intros Env Q s r t k M E Nt W;unfold cell_body in Q;destruct(price _ _ _ _ _)as[o|]eqn:B;[injection Q as<-|discriminate Q].
exact(proj1(price_sound _ _ 400 F(known_ok F m[]Env(List.Forall_nil _)) (YkXp F m Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End QdJP.
Module QdJQ.
Import QarI QOf QAP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import Qw7 Qrk QAF QMR Qju Qagy.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaF QaK QJ Qaf Qaa Qba Qcg Qa1 QbE Qcv Qbz Qiq QkA Qai QbG QaM QDn Qrk QgC Qxc Qlp QoN.
Open Scope N_scope.
Open Scope N_scope.
Import Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QoN Qlp QcIG Qv5 Qct Qek QHj Qel.
Import QZp QXI Qr5.
Import Qael Qaeu Qao SiteTracker QU Qac.
Import Qaep Qaex Qaey QBS Qaf0 Qaf2.
Import Qaet QafK QafO.
Import QahU Qrr QGO Qi0 QnJ QAP QaJU.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2.
Import Qw7 Qrk QAF QMR Qju Qagy QahP QahO Qagn QafJ Qmx Qaeh Qaei Qaf1.
 
Theorem YkXr:covered_starts(fun _ _ s0 k=>YbFl QG.entry_call(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS YkOE)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdzC input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRn(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdSc input ctxt s0 k D Sites(YdSk input ctxt s0 k D)Entries P)as Measured.
exact(YdQF start M(YdRk start M B Sites)
(YdQH QG.entry_call start M Measured)).
Qed.
End QdJQ.
Module QEl.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8 Qek Qel Qni Qke QdJI QdJG QdJK QDi QdJP QdJQ Qmx Qaea QCt QjJ Qqd Qav Qaj Qe4.
Open Scope N_scope.
 
 
Definition over(l:list(mlstring*N))f:=match sharp_listed l f with Some n=>Some n|None=>YkVH f end.
Definition Y2Z l:=covered_starts(fun _ _ s0 k=>YiD QG.entry_call(set_clock k s0) (over l)).
Lemma YkXs:Y2Z[].
Proof. refine(YbT _ _ _ YgS);intros input ctxt s0 k _ f args p sh n D Q;apply Ye1;exact(YkVK _ _ _ _ _ _ D Q). Qed.
Lemma YNC l f args p sh n:Y2Z l ->FLOOKUP Yh f=Some(args,(p,sh)) ->Yjx p n ->Y2Z((f,n)::l).
Proof.
intros E D B;refine(YbT _ _ _(Yav _ _ E B));intros input ctxt s0 k(Env&Bu)g args' q sh' m D' Q.
unfold over in Q;cbn[sharp_listed]in Q;destruct(bool_decide(g=f))eqn:G.
- apply bool_decide_spec in G;subst g;rewrite D in D';injection D' as<- <- <-;injection Q as<-;exact Bu.
- exact(Env _ _ _ _ _ D' Q).
Qed.
Lemma YkXt l p n:Y2Z l ->YmC(over l)2 p=Some n ->Yjx p n.
Proof. intros E Q;refine(YbT _ _ _ E);intros input ctxt s0 k Env;exact(YW4 _ _ _ 2 Env p n Q). Qed.
Lemma covered_step l f args p sh n:Y2Z l ->FLOOKUP Yh f=Some(args,(p,sh)) ->YmC(over l)2 p=Some n ->Y2Z((f,n)::l).
Proof. intros E D Q;exact(YNC l f args p sh n E D(YkXt l p n E Q)). Qed.
 
Definition finish_price:N:=237429633800409.
Definition walk_row:N:=237651256625762.
Definition walk_table:=List.fold_left(fun(m:Yos)(a:mlstring*N)=>m|+a)sharp_rows FEMPTY.
Lemma YkXu F:forall l(m:Yos),(forall f n,List.In(f,n)l ->forall args p sh,FLOOKUP Yh f=Some(args,(p,sh)) ->@Yci F YI p n) ->
@Ydt F(YaW m) ->@Ydt F(YaW(List.fold_left(fun(m:Yos)(a:mlstring*N)=>m|+a)l m)).
Proof.
induction l as[|[g n]r IH];intros m H E;[exact E|];cbn[List.fold_left];apply IH;[intros f k I;exact(H f k(or_intror I))|].
intros f args p sh k D Q;unfold YaW in Q;rewrite FLOOKUP_UPDATE in Q;destruct(decide(g=f))as[<-|_].
- injection Q as<-;exact(H g n(or_introl eq_refl)_ _ _ D).
- exact(E _ _ _ _ _ D Q).
Qed.
Lemma YkXv F f n:List.In(f,n)sharp_rows ->forall args p sh,FLOOKUP Yh f=Some(args,(p,sh)) ->@Yci F YI p n.
Proof.
intros Q args p sh D;pose proof(proj1(List.forallb_forall _ _)YkVI _ Q)as C;cbn[fst snd]in C.
destruct(YaW sharp_table f)as[m|]eqn:L;[|discriminate C];apply N.eqb_eq in C;subst m;exact(YkVG F _ _ _ _ _ D L).
Qed.
Lemma YkXw F:@Ydt F(YaW walk_table).
Proof.
apply YkXu;[|intros f args p sh n D Q;exact(YaK1 _ _ _ _ _ D Q)].
intros f n I args p sh D;exact(YkXv F f n I args p sh D).
Qed.
Lemma walk_checked:cell_body walk_table(Yi guestFn__node_rlp_finish)=Some finish_price/\cell_body(walk_table|+ (strlit "_node_rlp_finish",finish_price))YiB=Some walk_row.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque walk_table sharp_rows.
Lemma finish_decl:FLOOKUP Yh(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yi guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem walk_row_work F:@Yci F YI YiB walk_row.
Proof.
destruct walk_checked as(A&B);refine(YkXq F _ _ _ _ B).
exact(Ymx _ _ _ _ _ _(YkXw F)finish_decl(YkXq F _ _ _(YkXw F)A)).
Qed.
Definition fill_loop_price:=4+(4+walk_row)*YbFh.
Theorem sharp_walk_work {F} root(start:state 64 F):YbFl root start ->Yb2 root start(While YiT YiB)fill_loop_price.
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While YiT YiB)st/\mapped st/\
((~Yb0M YiT st/\j=0) \/exists ptr chain,Ymk st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+walk_row)*walk_rank sp frames);
[|unfold fill_loop_price;pose proof(YbFi _ _ _ Layout);nia].
eapply(Ynt YI YiT YiB inv walk_row);
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0M YiT st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(walk_row_work F(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFi _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1F YiB eq_refl F _ _ Body).
- assert(Next:reached root start(While YiT YiB)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YQ _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0M YiT u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFk;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Definition fill_price:N:=123867876038894569015.
Lemma fill_checked:normal_quote_using(fun _ _=>Some((4+walk_row)*YbFh))(over[])(Yi guestFn__node_rlp_fill)=Some fill_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque over walk_row YbFh.
Theorem fill_covered:Yjx(Yi guestFn__node_rlp_fill)fill_price.
Proof.
refine(YbT _ _ _(Yav _ _ YkXs YkXr));intros input ctxt s0 k(Env&Size).
refine(YVu _ _ _ _ Env _ _ _ fill_checked).
cbn[Yi guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;apply(f_equal(fun x:option N=>match x with Some n=>n|None=>0 end))in P;cbn beta iota in P;subst e.
exact(sharp_walk_work _ _ Size).
Qed.
Theorem deletion_covered:Yjx(Yi guestFn__mpt_delete_node_body)deletion_literal.
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ YkVh)));intros input ctxt s0 k(D& (M&_) &Descent);unfold start_setup in D.
set(start:=set_clock k s0)in*.
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
change deletion_literal with YkWB;exact(YkWC start M B Descent).
Qed.
Local Transparent over walk_row YbFh.
Definition trie_layers:list(mlstring*N):=[(strlit "_mpt_insert_node",insertion_literal);(strlit "_mpt_delete_node_body",deletion_literal);(strlit "_node_rlp_fill",fill_price)].
Definition set_price:N:=5950238250006360387404.
Definition root_price:N:=123867887013455658261.
Definition trie_tops:list(mlstring*N):=[(strlit "mpt_root",123867887013455658261);(strlit "mpt_set",5950238250006360387404);(strlit "node_hash",123867879361636006959);(strlit "node_rlp",123867876038894569060);(strlit "_mpt_delete_node",5950238237352131570466)].
Fixpoint layered(l m:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>andb(match FLOOKUP Yh f with None=>false|Some(_,(p,_))=>match YmC(over(r++m))2 p with Some k=>k=?n|None=>false end end)(layered r m)end.
Lemma YkXx m:Y2Z m ->forall l,layered l m=true ->Y2Z(l++m).
Proof.
intro E;induction l as[|[f n]r IH];intro Q;[exact E|];cbn[layered]in Q;apply andb_true_iff in Q as[H Q].
destruct(FLOOKUP Yh f)as[[args[p sh]]|]eqn:D;[|discriminate H].
destruct(YmC _ _ _)as[k|]eqn:C;[|discriminate H];apply N.eqb_eq in H;subst k.
exact(covered_step _ f args p sh n(IH Q)D C).
Qed.
Lemma tops_checked:layered trie_tops trie_layers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma tops_named:over(trie_tops++trie_layers)(strlit "mpt_set")=Some set_price/\over(trie_tops++trie_layers)(strlit "mpt_root")=Some root_price.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque over.
Lemma layers_covered:Y2Z trie_layers.
Proof.
refine(YNC _ _ _ _ _ _ _ Yb1Y insert_covered).
refine(YNC _ _ _ _ _ _ _ Yb1Z deletion_covered).
exact(YNC _ _ _ _ _ _ YkXs Yb1a fill_covered).
Qed.
Theorem trie_env_covered:Y2Z(trie_tops++trie_layers).
Proof. exact(YkXx _ layers_covered _ tops_checked). Qed.
Theorem sharp_set:Yjx YkSm set_price.
Proof. refine(YbT _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1b(proj1 tops_named)). Qed.
Theorem sharp_root:Yjx YkSn root_price.
Proof. refine(YbT _ _ _ trie_env_covered);intros input ctxt s0 k Env;exact(Env _ _ _ _ _ Yb1c(proj2 tops_named)). Qed.
End QEl.
Module QdJR.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1.
 
Definition chain(a:word 64)w i:Prop:=i=0 \/(YPB<=w2n a/\w2n a+w*(i-1)<YcR).
Lemma YkXy a w i:0<w ->chain a w i ->YPB<=w2n(a+n2w(w*i))%w/\w2n(a+n2w(w*i))%w<YcR ->w*(i+1)<2^63 ->chain a w(i+1).
Proof.
intros W C H S;right;destruct C as[->|[L U]].
- replace(w*0)with 0 in H by lia;rewrite(proj1 WORD_ADD_0)in H;lia.
- assert(E:w2n(a+n2w(w*i))%w=w2n a+w*i).
{ assert(D:i=0 \/1<=i)by lia;destruct D as[->|D];[replace(w*0)with 0 by lia;rewrite(proj1 WORD_ADD_0);lia|].
rewrite(sum_value a(n2w(w*i)));rewrite small_word by(unfold wrap;lia);[reflexivity|].
unfold wrap,YcR in*;nia. }
rewrite E in H;lia.
Qed.
Lemma YkXz a w i:0<w ->chain a w i ->w*i<=Yje+w.
Proof. intros W[->|[L U]];unfold YPB,YcR,Yje in*;nia. Qed.
Lemma cell_place a:ordinaryDomain a ->YPB<=w2n a/\w2n a<YcR.
Proof. intro H;apply YkPM in H;lia. Qed.
Lemma both_ok F f n P Q:@spec_ok F f(priced n P) ->@spec_ok F f(returns Q) ->@spec_ok F f(priced n(fun vs v=>P vs v/\Q vs v)).
Proof.
intros A B ps body sh D s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof(A ps body sh D s w vs(fun j=>j<=n vs)(fun v _ j=>j<=n vs/\P vs v)M W L Sh(conj(fun j H=>H) (fun v w' j H H'=>conj H H'))r t k E Nt K)as X.
pose proof(B ps body sh D s w vs(fun _=>True)(fun v _ _=>Q vs v)M W L Sh(conj(fun j=>I) (fun v w' j H=>H))r t k E Nt K)as Y.
destruct r as[[]|];try exact(Hx k X).
destruct X as(w1&W1&X1&X2),Y as(w2&W2&Y1);exists w1;split;[exact W1|exact(Hr _ _ _ X1(conj X2 Y1))].
Qed.
Definition YkY0(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[_;panSem.Val(Word s);panSem.Val(Word n)]=>n<>n2w 1 ->inside s(w2n n)|_=>True end.
Lemma YkY1 F:@spec_ok F(strlit "rlp_encode_bytes") (returns YkY0).
Proof.
eapply(body_ok F[(strlit "rlp_write_header",_);(strlit "memcpy",_)]10);[tables;[exact(YkRt F)|exact(YkPl F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[s]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_encode_bytes;walk;try apply Hx.
all:apply Hr;unfold YkY0.
all:try match goal with C:YkPj _ _|- _=>intros _;exact C end.
all:use_equal;intro N;exfalso;exact(N eq_refl).
Qed.
Theorem YkY2 F:@spec_ok F(strlit "rlp_encode_bytes") (priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end) (fun vs v=>YPe vs v/\YkY0 vs v)).
Proof. exact(both_ok F _ _ _ _(YkS0 F) (YkY1 F)). Qed.
Import QDi QEl.
Local Transparent Yh guestAst.
Lemma YkY3:YlN(strlit "access_list_payload_len") (YkVB(strlit "access_list_payload_len")) (Yi guestFn_access_list_payload_len)One/\
YlN(strlit "auth_list_payload_len") (YkVB(strlit "auth_list_payload_len")) (Yi guestFn_auth_list_payload_len)One/\
YlN(strlit "auth_payload_len") (YkVB(strlit "auth_payload_len")) (Yi guestFn_auth_payload_len)One/\
YlN(strlit "tx_put_u256") (YkVB(strlit "tx_put_u256")) (Yi guestFn_tx_put_u256)One/\
YlN(strlit "rlp_encode_word") (YkVB(strlit "rlp_encode_word")) (Yi guestFn_rlp_encode_word)One/\
YlN(strlit "rlp_list_header_len") (YkVB(strlit "rlp_list_header_len")) (Yi guestFn_rlp_list_header_len)One/\
YlN(strlit "rlp_encode_list_header") (YkVB(strlit "rlp_encode_list_header")) (Yi guestFn_rlp_encode_list_header)One.
Proof. unfold YlN;vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh guestAst.
Lemma YkY4 F:@Yci F YI(Yi guestFn_tx_put_u256)13100.
Proof.
refine(YkSd[(strlit "heap_mark",_);(strlit "alloc",_);(strlit "u256_to_be_min",_);(strlit "rlp_encode_bytes",_);(strlit "heap_release",_)]20 _[strlit "dst";strlit "v"]_ _ _);[tables;[exact(YkS3 F)|exact(YY3 F)|exact(YkS9 F)|exact(YkS0 F)|exact(YkS4 F)]|].
intros[|dst[|a[|? ?]]]w kx L Hx;try discriminate L;clear L.
destruct dst as[[?]|?|? ?];unfold guestFn_tx_put_u256;walk.
all:try closes.
Qed.
Definition YkY5:N:=10^23.
Definition YkY6:specs:=[(strlit "access_list_payload_len",Ygf YkY5);(strlit "auth_list_payload_len",Ygf YkY5);(strlit "auth_payload_len",Ygf 2000);
(strlit "tx_put_u256",Ygf 13100);(strlit "rlp_encode_word",Ygf 390);(strlit "rlp_list_header_len",Ygf 200);(strlit "rlp_encode_list_header",Ygf 390);
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end) (fun vs v=>YPe vs v/\YkY0 vs v))].
Lemma row_spec F f args p sh n:FLOOKUP Yh f=Some(args,(p,sh)) ->(match YkVH f with Some m=>m<=?n|None=>false end)=true ->@spec_ok F f(Ygf n).
Proof.
intros D Q;destruct(YkVH f)as[m|]eqn:L;[|discriminate Q];apply N.leb_le in Q.
refine(YxX F f args p sh n D _);intros s r t k M E Nt K;eapply N.le_trans;[exact(YkVK F f args p sh m D L s r t k M E Nt K)|exact Q].
Qed.
Lemma YkY7 F:@specs_ok F YkY6.
Proof.
destruct YkY3 as(D1&D2&D3&D4&D5&D6&D7).
unfold YkY6.
apply specs_cons;[refine(row_spec F _ _ _ _ _ D1 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D2 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YxX F _ _ _ _ _ D4(YkY4 F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YkY2 F)|apply specs_nil].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YsN,Yje in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
 
Ltac stuck Hx:=match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[apply Hx;nums|split;intro;walk;apply Hx;nums]]end.
Lemma YkY8 b w i q:0<w ->w<2^20 ->chain b w i ->q=(b+n2w i*n2w w)%w ->YPB<=w2n q/\w2n q<YcR ->chain b w(i+1).
Proof.
intros W S C ->P;pose proof(YkXz b w i W C)as Top;unfold Yje in Top.
rewrite word_mul_n2w in P;replace(i*w)with(w*i)in P by lia;apply(YkXy b w i W C P);change(2^63)with 9223372036854775808;change(2^20)with 1048576 in S;lia.
Qed.
Lemma YkY9 s n:inside s n ->n<>0 ->YPB<=w2n s/\w2n s<YcR.
Proof. unfold inside;lia. Qed.
Definition YkYA:N:=10^15.
Theorem YkYB F:@Yci F YI(Yi guestFn_tx_put_blob_hashes)YkYA.
Proof.
refine(YkSd YkY6 30 _[strlit "dst";strlit "buf";strlit "n"]_(YkY7 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkYA in Hx;change(10^15)with 1000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_blob_hashes,YkY6;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "dst",ValWord d);(strlit "buf",ValWord b);(strlit "n",ValWord n)] /\chain b 32 i/\a<=2000+3000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|unfold after;lia]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXz b 32 i eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with S:_/\YkY0 _ _|- _=>destruct S as[_ S];unfold YkY0 in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
refine(YkY8 b 32 i _ eq_refl eq_refl Ch eq_refl _);match goal with S:inside _ _|- _=>refine(YkY9 _ _ S _)end;vm_compute;discriminate. }
all:stuck Hx.
Qed.
Lemma YkYC(a b c:word 64):(a+b+c)%w=(a+c+b)%w.
Proof. rewrite<-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition YkYD:N:=10^24.
Theorem YkYE F:@Yci F YI(Yi guestFn_tx_put_authorizations)YkYD.
Proof.
refine(YkSd YkY6 30 _[strlit "dst";strlit "recs";strlit "n"]_(YkY7 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkYD in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,YkY6,YkY5;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i/\a<=100000000000000000010000+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXz(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w|- _=>exact(YkY8 _ 120 i _ eq_refl eq_refl Ch(YkYC _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition YkYF:N:=10^24.
Theorem YkYG F:@Yci F YI(Yi guestFn_tx_put_access_list)YkYF.
Proof.
refine(YkSd YkY6 60 _[strlit "dst";strlit "recs";strlit "n"]_(YkY7 F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold YkYF in Hx;change(10^24)with 1000000000000000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,YkY6,YkY5;change(10^23)with 100000000000000000000000;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i/\a<=100000000000000000010000+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkXz(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with|- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;apply(Yfm(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j/\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];intros l u' e(j&p' &q' & -> &Ch' &Co');pose proof(YkXz keys 32 j eq_refl Ch')as Top';unfold Yje in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_/\YkY0[_;_;panSem.Val(Word(n2w 32))]_|- _=>destruct S as[_ S];unfold YkY0 in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YkY8 _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _|- _=>refine(YkY9 _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w|- _=>exact(YkY8 _ 24 i _ eq_refl eq_refl Ch(YkYC _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QdJR.
Module QdJS.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1 QdJR QaGD Q4P QZw.
 
Definition YkYH:prog 64:=While Ybwc YbwU.
Definition YkYI:prog 64:=While(Cmp Less(Var Local(strlit "j")) (Var Local(strlit "ns")))
(Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)]];panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 0)]);panLang.Const(n2w 20)])
(Seq(panLang.Call(Some(None,None)) (strlit "memcpy") [Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)];Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 8)]);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 32)]];panLang.Const(n2w 32)])
(Seq(panLang.Assign Local(strlit "k") (Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)])) (panLang.Assign Local(strlit "j") (Op asm.Add[Var Local(strlit "j");panLang.Const(n2w 1)]))))).
Lemma YkYJ:YkYH=YkYI.
Proof. reflexivity. Qed.
Definition YkYK:N:=10^13.
Definition YkYL:specs:=[(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YiL(w2n n)|_=>0 end)copied)].
Lemma YkYM F:@specs_ok F YkYL.
Proof. apply specs_cons;[exact(YkRy F)|apply specs_nil]. Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiL,Yje in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Local Ltac see:=repeat match goal with H:?T|- _=>lazymatch type of T with Prop=>idtac H ":" T;fail|_=>fail end end;match goal with|- ?g=>idtac "GOAL" g end.
Theorem YkYN F:@Yci F YI YkYH YkYK.
Proof.
refine(YsU F YkYL 30 _[strlit "j";strlit "ns";strlit "acc2";strlit "al_keys";strlit "k"]_(YkYM F)_).
intros vs w L;destruct vs as[|j[|ns[|acc[|ak[|k[|? ?]]]]]];try discriminate L;clear L.
unfold YkYK;change(10^13)with 10000000000000.
rewrite YkYJ;unfold YkYI,YkYL.
destruct j as[[j]|?|? ?],ns as[[ns]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Yfm(fun l _ a=>exists m,l=[(strlit "j",ValWord(j+n2w m)%w);(strlit "ns",ValWord ns);(strlit "acc2",acc);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\chain(ak+k*n2w 52)%w 52 m/\a<=2000+3000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXz _ 52 m eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[cbv beta;nums|split;intro G;walk].
all:cbv beta;try solve[nums].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]].
match goal with S:copied[Val(Word(ak+(k+n2w m)*n2w 52)%w);_;_]_|- _=>cbn[copied]in S;pose proof(YkY9 _ _ S ltac:(vm_compute;discriminate))as P end.
replace(ak+(k+n2w m)*n2w 52)%w with(ak+k*n2w 52+n2w(52*m))%w in P.
2:{ rewrite<-(n2w_w2n ak),<-(n2w_w2n k),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXy _ 52 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
all:see.
Qed.
End QdJS.
Module QdJT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq QRI QLK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Q81 QTK Q62 QND Qc2y Q4F QlA Qcdv Qzw QUW Qcdz Qcdy QeT QXW QAV Q7C Qcu8 QUN Q6u.
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QtT QaO Qbj QdIo QdIp QdJS Q4P QaT Qcl Qqx.
 
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint seq_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&seq_spine b|Dec _ _ _ b=>seq_spine b|DecCall _ _ f _ b=>allowed f&&seq_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma YkYO {F} p:seq_spine p=true ->forall(s t:state 64 F)goal,panSem.code s=Yh ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(Yfi _ _ _ _ C Edge)as Cu;cbn[seq_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Definition YkYP(m:prog 64->bool)(goal:prog 64)(early:prog 64->bool)(anchor:prog 64):Prop:=
(forallb(cut_entry Yvl m(fun _=>true))(functions guestAst)=true/\
Yfc Yvl m(fun _=>true)QG.entry_call=true/\
Yfc Yvl m(fun _=>true)goal=false) /\
forallb(YaG m YxP)(functions guestAst)=true/\
seq_spine m YxP Yai=true/\m goal=true/\
first_before early m Yai=Some anchor.
Theorem YkYQ {F}(start x:state 64 F)m goal early anchor:YkYP m goal early anchor ->mapped start ->reached QG.entry_call start goal x ->exists u,reached QG.entry_call start anchor u/\caller_path m goal x anchor u.
Proof.
intros((Closed&Root&Bad) &Ex&Check&Hit&First)M Site.
destruct array_route as(_&_&_&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(YkYO _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path Hit)as Way.
destruct(YwK _ _ _ _ _ _ _ Way First)as(e&Early&Tail).
exists e;split;[|exact Tail].
eapply Yn;[exact Seen|exact(cut_path_reaches _ _ _ _ _ Early)].
Qed.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,YkYP m goal YDl Yno ->spine_slot m(strlit "nal")YXp=true ->m Yno=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,YkYP m goal(Yfd "al_keys")YuZ ->spine_slot m(strlit "nkeys")YuZ=true ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=YkOs).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ YkOq))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yae _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yno u ->Yo u array ->YhoX u array).
{ intros u array Ru Hp;apply(YkOr 2 start u array);refine(Rows0(Yf0 2 u)array(YlO 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkYQ start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&_&Fit).
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&_).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yno in P0.
inversion P0;subst;[exfalso;unfold Yno in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YXp _|-_=>assert(Edge:child_run Yno u YXp(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yno;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwm u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(YxA _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yz)with 2952790016 in Lim;unfold address_limit;lia.
- intros m goal x Route Slot R;destruct(YkYQ start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeG _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=YkOs).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(YemL u t array Cu H Fit Nal Way)|unfold YkOs;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(YemP u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split;[|exact Lc].
unfold Ya;rewrite(YxA _ _ _ _ _ _ Path Slot);exact Kc.
Qed.
 
Definition YkYR(i:mlstring) (n:exp 64 ->bool) (p:prog 64):bool:=match p with While(Cmp Less(Var Local j)e)b=>bool_decide(j=i) &&n e|_=>false end.
Definition is_local(x:mlstring) (e:exp 64):bool:=match e with Var Local y=>bool_decide(x=y)|_=>false end.
Definition YkYS(x:mlstring) (e:exp 64):bool:=match e with Op asm.Add[Var Local y;panLang.Const _]=>bool_decide(x=y)|_=>false end.
Definition heads(m:prog 64->bool) (p:prog 64):bool:=match p with Seq a _=>m a|_=>false end.
Definition YkYT(m:prog 64->bool) (p:prog 64):bool:=match p with Seq(Assign Local _(panLang.Const _))b=>m b|_=>false end.
Definition YkYU(m:prog 64->bool)i loop rest:Prop:=
(forallb(YqQ m YlH)(functions guestAst)=true/\YeY(Yi4 m)QG.entry_call=[Seq loop rest;loop]) /\
YpW(heads m) (Seq(Assign Local i(panLang.Const(n2w 0))) (Seq loop rest)) /\m loop=true.
Lemma YkYV {F} m(u s:state 64 F)p q:forallb(YqQ m YlH)(functions guestAst)=true ->panSem.code u=Yh ->child_run p u q s ->m q=true ->Yi4 m p=true.
Proof.
intros D C Edge Hit;destruct Edge;cbn[Yi4];rewrite ?Hit,?orb_true_r;try reflexivity.
- destruct(negb _);rewrite Hit,?orb_true_r;reflexivity.
- pose proof(Yb2W m YlH D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
- pose proof(Yb2W m YlH D _ _ _ _ _ _ C H Hit)as Bad;discriminate Bad.
Qed.
Theorem loop_entry {F} m i g b rest(start u s:state 64 F)q:YkYU m i(While g b)rest ->panSem.code start=Yh ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->Ya s i(n2w 0) /\exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x.
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(YkYV m u s q _ D(YP _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc4 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(Yko _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaS|exists x;split;[exact Rx|reflexivity]].
Qed.
 
Definition YkYW(m:prog 64->bool):prog 64:=match YeY m QG.entry_call with[p]=>p|_=>panLang.Skip end.
Definition warm_mark:=YkYR(strlit "i") (YkYS(strlit "nal")).
Definition YkYX:=YkYR(strlit "i") (is_local(strlit "nkeys")).
Definition copy_mark(p:prog 64):bool:=match p with While _(Dec x _ _ _)=>bool_decide(x=strlit "acc2")|_=>false end.
Definition body_of(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition YkYY(m:prog 64->bool):prog 64:=match YeY(Yi4 m)QG.entry_call with Seq _ r::_=>r|_=>panLang.Skip end.
Definition YkYZ:exp 64:=Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)].
Definition YkYa:exp 64:=Var Local(strlit "nal").
Definition YkYb:exp 64:=Var Local(strlit "nkeys").
Definition warm_body:=body_of(YkYW warm_mark).
Definition YkYc:=body_of(YkYW YkYX).
Definition warm_loop:=While(below(strlit "i")YkYZ)warm_body.
Definition YkYd:=While(below(strlit "i")YkYb)YkYc.
Definition copy_loop:=While(below(strlit "i")YkYa)YX1.
Definition Y7m m(loop:prog 64):=Seq(Assign Local(strlit "i") (panLang.Const(n2w 0))) (Seq loop(YkYY m)).
Definition entry_mark m:=YkYT(heads m).
Lemma YkYe:YkYU warm_mark(strlit "i")warm_loop(YkYY warm_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYf:YkYU YkYX(strlit "i")YkYd(YkYY YkYX).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYg:YkYU copy_mark(strlit "i")copy_loop(YkYY copy_mark).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYh:YkYP(entry_mark warm_mark) (Y7m warm_mark warm_loop)YDl Yno/\
spine_slot(entry_mark warm_mark) (strlit "nal")YXp=true/\entry_mark warm_mark Yno=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYi:YkYP(entry_mark copy_mark) (Y7m copy_mark copy_loop)YDl Yno/\
spine_slot(entry_mark copy_mark) (strlit "nal")YXp=true/\entry_mark copy_mark Yno=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYj:YkYP(entry_mark YkYX) (Y7m YkYX YkYd) (Yfd "al_keys")YuZ/\
spine_slot(entry_mark YkYX) (strlit "nkeys")YuZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma loop_shapes:framed(strlit "nal")warm_body=true/\framed(strlit "nal")YX1=true/\framed(strlit "nkeys")YkYc=true/\
framed_stride(strlit "i")warm_body=Some 1/\framed_stride(strlit "i")YX1=Some 1/\framed_stride(strlit "i")YkYc=Some 1 .
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma Ycdr {F} x b(st u:state 64 F)r pos:framed x b=true ->(r=None \/r=Some Continue) ->eval st(Var Local x)=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u(Var Local x)=Some(ValWord pos).
Proof.
intros Fr Way E Run;cbn[eval]in*;pose proof(Ybi x b Fr(dec_clock st)u r Run ltac:(destruct Way as[->| ->];exact I))as K.
rewrite K;exact E.
Qed.
Lemma YkYk {F} (s:state 64 F)i x v w:x<>i ->Ya s x w ->eval(set_var i v s) (Var Local x)=Some(ValWord w).
Proof. intros N H;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Lemma YkYl:framed_stride(strlit "i")warm_body=Some 1.
Proof. apply loop_shapes. Qed.
Lemma YkYm:framed_stride(strlit "i")YX1=Some 1.
Proof. apply loop_shapes. Qed.
Lemma YkYn:framed_stride(strlit "i")YkYc=Some 1.
Proof. apply loop_shapes. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYe(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYg(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkYd s ->q<>YkYd ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y7m YkYX YkYd)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkYf(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y7m warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYh as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y7m copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkYi as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y7m YkYX YkYd)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=YkOs.
Proof. destruct YkYj as(A&B);exact(proj2 Counts _ _ x A B). Qed.
Theorem warm_loop_work row:Yb2 QG.entry_call start warm_body row ->Yb2 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkYZ)warm_body row(address_limit+1)).
Proof.
apply YkOv;[discriminate|exact(YkYl)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkYZ in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdr(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkYZ;cbn[eval OPT_MMAP];pose proof(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs in*;lia].
Qed.
Theorem copy_loop_work row:Yb2 QG.entry_call start YX1 row ->Yb2 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkYa)YX1 row address_limit).
Proof.
apply YkOv;[discriminate|exact(YkYm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nal")YX1 st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs in*;lia].
Qed.
Theorem slots_loop_work row:Yb2 QG.entry_call start YkYc row ->Yb2 QG.entry_call start YkYd(scan_cost(below(strlit "i")YkYb)YkYc row YkOs).
Proof.
apply YkOv;[discriminate|exact(YkYn)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "nkeys")YkYc st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(YkYk x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,YkOs in*;lia].
Qed.
End Loops.
End QdJT.
Module QdJU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq QRI QLK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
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
Import Q81 QTK Q62 QND Qc2y Q4F QlA Qcdv Qzw QUW Qcdz Qcdy QeT QXW QAV Q7C Qcu8 QUN Q6u.
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QdIo QdJS Q4P QtT QaO Qbj QdIp QaT Qcl Qqx QdJT QlZ QU.
 
Definition eighteen:exp 64:=panLang.Const(n2w 18).
Definition is_18(e:exp 64):bool:=match e with panLang.Const w=>w2n w=?18|_=>false end.
Definition YkYo:=YkYR(strlit "i")is_18.
Definition YkYp:=body_of(YkYW YkYo).
Definition fixed_loop:=While(below(strlit "i")eighteen)YkYp.
Definition YkYq:=YkYR(strlit "i") (is_local(strlit "dcap")).
Definition YkYr:exp 64:=Var Local(strlit "dcap").
Definition deletion_row:=body_of(YkYW YkYq).
Definition YkYs:prog 64:=Q8B.scan_body.
Definition YkYt:=While(below(strlit "i")YkYr)deletion_row.
Definition set_i:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition YkYu:=Seq set_i YkYt.
Lemma deletion_shape:YkYs=Dec(strlit "dcap")One(panLang.Load One(increment(strlit "del") (n2w 24)))YkYu.
Proof. vm_compute;reflexivity. Qed.
Lemma YkYv:YkYU YkYo(strlit "i")fixed_loop(YkYY YkYo).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YkYw(p:prog 64):bool:=match p with Seq _ b=>YkYq b|_=>false end.
Lemma YkYx:(forallb(YqQ YkYq YlH)(functions guestAst)=true/\YeY(Yi4 YkYq)QG.entry_call=[YkYu;YkYt]) /\
YpW YkYw YkYs/\YkYq YkYt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YkYy:framed_stride(strlit "i")YkYp=Some 1/\framed_stride(strlit "i")deletion_row=Some 1/\framed(strlit "dcap")deletion_row=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem YkYz row:Yb2 QG.entry_call start YkYp row ->Yb2 QG.entry_call start fixed_loop(scan_cost(below(strlit "i")eighteen)YkYp row 18).
Proof.
apply YkOv;[discriminate|exact(proj1 YkYy)|vm_compute;reflexivity|intros st u pos r _ E _;exact E|].
intros q u s R E No.
destruct(loop_entry YkYo(strlit "i")_ _ _ start u s q YkYv(proj1 M)R E No ltac:(vm_compute;discriminate))as(Z&_).
split;[exact Z|exists(n2w 18);split;[reflexivity|vm_compute;discriminate]].
Qed.
Definition YkZ0 cap:Prop:=forall u,reached QG.entry_call start YkYs u ->mapped u ->Ye7s u(strlit "del")cap.
Theorem YkZ1 cap row:cap<2^63 ->YkZ0 cap ->Yb2 QG.entry_call start deletion_row row ->Yb2 QG.entry_call start YkYt(scan_cost(below(strlit "i")YkYr)deletion_row row cap).
Proof.
intros Small Count;destruct YkYy as(_&St&Fr).
apply YkOv;[discriminate|exact St|exact Small| |].
- intros st u pos r Way E Run;exact(Ycdr(strlit "dcap")deletion_row st u r pos Fr Way E Run).
- intros q u s R E No;destruct YkYx as((D&Only) &Par&Hit).
pose proof(YkYV YkYq u s q _ D(YP _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc4 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(Yko _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;inversion Step as[? ? ? ? ? v V Sh| | | | | | | | |];subst.
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YN8 _ _ _ _ _ Tab Slot V)as ->.
unfold YkYu in E;inversion E as[| |? ? ? w Run| | | | | | |];subst.
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
split;[apply YaS|exists pos;split;[|exact Le]].
unfold YkYr;apply YkYk;[discriminate|apply YaS].
Qed.
End Loops.
End QdJU.
Module QdJV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmO QJy Qav Qan Qaj Qbi Qcd QQ QahF Qai Qcw QUn Qaf QJ QxT QaS Qaa QN QG Qc1 Qae QaXF Qam Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YkZ2 {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start Yai u ->Y8 u.
Proof.
intros M B Standalone Pairs Time Site.
refine(YkO Ycqa start u Yai lower tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdJV.
Module QDR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcL QT QN QQ Qat QaE QbM QbR QbH QcB QjZ QAb Qa5h Qau Qa5c Qa5Z Qa5f Q4X Qa5i QFb QT4 Q4e QUy Qi9 Qix QfR Qj1 QJ Qaa Qax QG QcP Qai Qcw Qc8 Qav.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition YkZ3:=22707441533474650056188727544442778249766271068299790502938319450375478466438425106002181705047910.
Example free_builder_checked:YmC Yatp 2(Yi guestFn_update_builder_from_tx)=Some YkZ3.
Proof. vm_compute;reflexivity. Qed.
Definition YkZ4:=6+YkZ3+Yatt.
Example free_merge_checked:YmC(YbqS YkZ3 Yatt)0 YhS=Some YkZ4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YmC Yatp YkZ3 Yatt Yasb builder_table Yasp.
Lemma YkZ5 {F}:YaN1(@Yatf F)Yatp.
Proof.
intros f ps p sh h D P s r t k A M;exact(Qa3I.YafG _ _ _(Yata _ _(@Yasc F) (@YatK F)) (@Yasq F)f h P ps p sh D s M A r t k).
Qed.
Theorem YkZ6 {F}:@Y3J F(Yi guestFn_update_builder_from_tx)YkZ3.
Proof.
exact(Yath YTJ Yatj Yatp 2 YkZ5
_ _(f_equal fst incorporation_arena_checks)free_builder_checked).
Qed.
 
Lemma merge_env {F} (valid:prog 64 ->state 64 F ->Prop)b:YBK valid(Yi guestFn_update_builder_from_tx)b ->YaN1 valid(YbqS b Yatt).
Proof.
intros B f ps p sh n L Q;unfold YbqS in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yh(strlit "update_builder_from_tx")=Some([],(Yi guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yh(strlit "merge_tx_into_block")=Some([],(Yi guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;intros s r t k _ M;exact(@Yatv F s r t k M).
Qed.
Theorem YkZ7 {F}:@Y3J F YhS YkZ4.
Proof.
refine(Yath YTJ Yatj _ 0(merge_env Yatf _ _)_ _(f_equal snd incorporation_arena_checks)free_merge_checked).
intros s r t k A M;exact(YkZ6 s M A r t k).
Qed.
 
Definition merge_entry(p:prog 64):bool:=match p with Seq a _=>Yb5y(strlit "update_builder_from_tx")a|_=>false end.
Example merge_entry_scope:forallb(YaG merge_entry Yl4)(functions guestAst)=true/\forallb(YaG merge_entry Yjn)(functions guestAst)=true/\
excludes_site merge_entry Yjn Yf3=true/\merge_entry YhS=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkZ8 {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YhS u ->lower<=clock u ->Y8 u.
Proof.
intros M B U P;destruct merge_entry_scope as(A1&A2&A3&A4).
refine(YkO merge_entry start u YhS lower A1 A2 _ _ A3 _ _ M B U P A4).
- reflexivity.
- reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YkZ9 {F}(start:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Yb2 QG.entry_call start YhS YkZ4.
Proof.
intros M B U P s r t k At Ms;exact(YkZ7 s Ms(YkZ8 start s 0 M B U P At(N.le_0_l _))r t k).
Qed.
End QDR.
Module QCk.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QhT Qek Qel Qke Qoa Qni QDR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition YkZA(p:prices) (m i t:N):prices:=replaced(replaced(replaced(replaced p Transactions(window_rows t))SystemCall(Yant m i))Requests(Yanv m i))Withdrawals(Yarl+i).
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Theorem YkZB:Yjx YhS YkZ4.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts.
destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
exact(YkZ9(set_clock k s0)M B U P).
Qed.
End Facts.
End QCk.
Module QEw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ Qat QaE QcS QbM QbR QmB QbH QcB QjZ QAb Qa5h Qau Qa5c Qa5Z Qa5f Q4X Qa5i QFb QT4 Q4e QUy Qi9 QaN QU QaY QaH Qa5b Qa5g QlZ Qtb QgV QDv QE2 QJ Qaa Qtc QDR.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition YkZC {F} root(start:state 64 F)limit:=count_at_site root start Ytg(strlit "outer")limit.
Definition YkZD:=Eval vm_compute in match YmC Yatp 1 YB2 with Some n=>n|None=>0 end.
Example mapped_outer_row_checked:YmC Yatp 1 YB2=Some YkZD.
Proof. vm_compute;reflexivity. Qed.
Definition YkZE limit:=1+(YI Ye85+
(1+(YI Ye86+(1+(Ye81 YkZD limit YB2+YI Ye83))))).
Definition YkZF(n:N) (p:prog 64):option N:=match p with Seq(Assign Local key _)_=>if decide(key=strlit "cap")then Some n else None|_=>None end.
Definition YkZG:=counted_loop_extra Yatp 2.
Definition YkZH limit:=region_quote(YkZF(YkZE limit))YkZG Yatp(Yi guestFn_update_builder_from_tx).
Definition YkZI:=Eval vm_compute in match YkZH 4194304 with Some n=>n|None=>0 end.
Example outer_builder_checked:YkZH 4194304=Some YkZI.
Proof. vm_compute;reflexivity. Qed.
Example one_region n:marked_regions(YkZF n) (Yi guestFn_update_builder_from_tx)=[(Ytg,n)].
Proof. reflexivity. Qed.
Definition YkZJ:=6+YkZI+Yatt.
Example outer_merge_checked:YmC(YbqS YkZI Yatt)0 YhS=Some YkZJ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YmC region_quote marked_regions Yatp YkZI Yatt YkZD YTJ YB2 YkZF counted_loop_extra.
Lemma YkZK {F} root(start:state 64 F):YaN1(YM4 root start)Yatp.
Proof. intros f ps p sh n L Q s r t k[_ A]M;exact(YkZ5 f ps p sh n L Q s r t k A M). Qed.
Lemma YkZL {F} root(start:state 64 F):YBK(YM4 root start)YB2 YkZD.
Proof.
intros s r t k[_ A]M;exact(Yath YTJ Yatj Yatp 1 YkZ5
_ _(f_equal(fun x=>snd(snd x))builder_outer_controls)mapped_outer_row_checked s M A r t k).
Qed.
Lemma YkZM {F} root(start:state 64 F)limit:YkZC root start limit ->YBK(YM4 root start)Ytg(YkZE limit).
Proof.
intros Tables s r t k[R A]M;destruct(Tables _ R M A)as(tab&pos&Outer&Slot&Count).
rewrite prep_shape in R|-*;unfold YkZE;apply Yc2G;intros v V C.
pose proof(YN8 _ _ _ _ _ Outer Slot V)as ->.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ C))as AfterCount.
apply Yc2G;intros z Z J;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ AfterCount(seq_right_run _ _ _ _ J))as BeforeLoop.
apply(@Ye82 F root start _ YB2 Ye83 pos YkZD(YI Ye83)limit).
- exact(f_equal snd builder_outer_controls).
- exact(YkZL root start).
- exact(Ye89 _ _).
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Lemma YkZN callee d g b extra:counted_loop_extra callee d g b=Some extra ->YmC callee d(While g b)=Some(YI(While g b)+extra).
Proof. Local Transparent YmC. intro H;unfold YmC;cbn[normal_quote_using];rewrite H;reflexivity. Qed.
Local Opaque YmC.
Theorem YkZO {F} root(start:state 64 F):YkZC root start 4194304 ->YBK(YM4 root start) (Yi guestFn_update_builder_from_tx)YkZI.
Proof.
intros Tables;refine(Y31(YkZF(YkZE 4194304))YkZG Yatp(YM4 root start) (arena_check YTJ)_(YkZK root start)_ _ _ _ outer_builder_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S M A Step)].
- apply YTQ;intros p j H;rewrite one_region in H;destruct H as[E|[]];injection E as<- <-;exact(YkZM root start 4194304 Tables).
- apply Yatg;[|exact(f_equal fst incorporation_arena_checks)].
intros g b Safe extra L s r t k[_ A]M;exact(Yath YTJ Yatj Yatp 2 YkZ5(While g b)_ Safe(YkZN _ _ _ _ _ L)s M A r t k).
Qed.
Theorem YkZP {F} root(start:state 64 F):YkZC root start 4194304 ->YBK(YM4 root start)YhS YkZJ.
Proof.
intros Tables;refine(@QJ.YaN4 F(YM4 root start) (arena_check YTJ)_(counted_loop_extra(YbqS YkZI Yatt)0)_(merge_env _ _(YkZO root start Tables))YhS _ _ outer_merge_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S Ms A Step)].
- apply Yatg;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaED _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QEw.
Module QEO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ.
Import Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YkZQ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->lower<=clock start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yk0a start lower.
Proof.
intros D start Meter Runs Bound U P.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Ycp _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
assert(Seeds2:YbY start(lower+1+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1+1)D U2 P2 Seeds2(Yjal start(lower+1+1)(lower+1+1+1)ltac:(lia)Rest)
(Yjaj start(lower+1+1)(lower+1+1+1+1)ltac:(lia)Txs) (Yix _ _(Yix _ _ Setters))
(Ynb start lower(lower+1+1)ltac:(lia)Auth)(proj1 Meter _ U2 P2)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaD start(lower+1+1+1+1+1))by exact(Yjmd input ctxt s0 k(lower+1)D(YjZf start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
exact(Yk0b input ctxt s0 k lower Yk0V Yk0W D U P Seeds Txs Rest Setters Auth(proj1 Meter _ U P)Roots Debits Clears Results Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)).
Qed.
End QEO.
Module QdJW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakl QaH Qos QU QQ Qad QN QT QaY Qae Qaf QaB Qac Qaw.
Import Qal4 Qakw Qamz Qan0 Qal3 Qal2 Qaky Qamx QanI QanJ Q5h Qcp QyJ Qaq Qas QaI Qnq Qab Qaa QG Qao QJ SiteTracker Qci Qax.
Open Scope N_scope.
Import QaQ QlZ Q4J Qdi Qfh Ql7 Qbd Qa9.
Open Scope N_scope.
 
Definition YUx {F} (s:state 64 F) (tab:word 64)limit:=exists pos,Yan s tab 24 pos/\w2n pos<=limit.
Lemma YkZR {F} (s:state 64 F)hp r:mapped s ->Ybd s hp r ->YUx s(Yx r) (YCT(table_stride r)).
Proof.
intros M(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof(Yatk _ _ _ _ _ _ _ _ _ M Lay)as(_&Count).
exists pos;split;[apply Lay|exact Count].
Qed.
Lemma YkZS {F} (s:state 64 F)key tab limit:YUx s tab limit ->Ya s key tab ->Ye7s s key limit.
Proof. intros(pos&Slot&Le)K;exists tab,pos;exact(conj K(conj Slot Le)). Qed.
Lemma YkZT {F} (s:state 64 F)tab a b:a<=b ->YUx s tab a ->YUx s tab b.
Proof. intros Le(pos&Slot&C);exists pos;split;[exact Slot|lia]. Qed.
 
Lemma Yg2J {F} (s:state 64 F)hp base spec r:mapped s ->YaR s base spec r ->Ybd s hp r ->Yan s base(record_offset spec) (Yx r) /\YUx s(Yx r) (YCT(record_stride spec)).
Proof. intros M(Slot&_&St)Rdy;split;[exact Slot|rewrite<-St;exact(YkZR s hp r M Rdy)]. Qed.
End QdJW.
Module QdJX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Section Heads.
Context {F:Type}.
Lemma YR8(s u:state 64 F)f args q:reached(panLang.Call(Some(None,None))f args)s q u ->
(q=panLang.Call(Some(None,None))f args/\u=s) \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))q u.
Proof.
intro R;induction R as[|p v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|(b&ls&rt&E&Path)].
- inversion Step;subst;right;do 3 eexists;split;[eassumption|apply reached_root].
- right;exists b,ls,rt;split;[exact E|eapply reached_child;eassumption].
Qed.
Lemma YkZU(s u:state 64 F)x sh e p q:reached(Dec x sh e p)s q u ->(q=Dec x sh e p/\u=s) \/exists val,eval s e=Some val/\child_run(Dec x sh e p)s p(set_var x val s) /\reached p(set_var x val s)q u.
Proof.
intro R;induction R as[|a v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|(val&E&Edge&Path)].
- pose proof Step as Edge;inversion Step;subst;right;eexists;split;[eassumption|split;[exact Edge|apply reached_root]].
- right;exists val;split;[exact E|split;[exact Edge|eapply reached_child;eassumption]].
Qed.
Lemma seq_head(s u:state 64 F)a b q:reached(Seq a b)s q u ->(q=Seq a b/\u=s) \/reached a s q u \/exists t,evaluate(a,s)=(None,t) /\reached b t q u.
Proof.
intro R;induction R as[|p v q w R IH Step];[left;auto|].
destruct IH as[(-> & ->)|[Path|(t&E&Path)]].
- inversion Step;subst;right;[left;apply reached_root|right;eexists;split;[eassumption|apply reached_root]].
- right;left;eapply reached_child;eassumption.
- right;right;exists t;split;[exact E|eapply reached_child;eassumption].
Qed.
Lemma YkZV(s u:state 64 F)k x e q:reached(Assign k x e)s q u ->q=Assign k x e/\u=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
End Heads.
Definition prep_mark(p:prog 64):bool:=match p with|Seq(Assign Local key(panLang.Load _(Op _(Var Local o::_))))_=>bool_decide(key=strlit "cap") &&bool_decide(o=strlit "outer")|_=>false end.
Definition Yxl(f:mlstring):bool:=negb(bool_decide(f=strlit "update_builder_from_tx")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&negb(bool_decide(f=strlit "process_unchecked_system_transaction")) &&negb(bool_decide(f=strlit "process_withdrawals")) &&YxP f.
Definition merge_mark:prog 64->bool:=Yb5y(strlit "incorporate_tx_into_block").
Example prep_scope:forallb(YaG prep_mark Yxl)(functions guestAst)=true/\
excludes_site prep_mark Yxl Ydk=true/\
excludes_site prep_mark Yxl(Seq Ye86 Ye87)=true/\
True.
Proof. split;[|split;[|split;[|exact Logic.I]]];vm_compute;reflexivity. Qed.
Example merge_cut:forallb(cut_entry merge_mark prep_mark Yxl)(functions guestAst)=true/\
Yfc merge_mark prep_mark Yxl Yai=true/\
Yfc merge_mark prep_mark Yxl Ytg=false/\
YeY merge_mark Yai=[Ybm;Ybm;Ybm;Ybm].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example prep_split:exists c q,Ytg=Seq(Assign Local(strlit "cap")c)q/\excludes_site prep_mark Yxl q=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example incorporation_split:exists q,Yi guestFn_incorporate_tx_into_block=Seq YbB q/\excludes_site prep_mark Yxl q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example prep_marked:prep_mark Ytg=true.
Proof. reflexivity. Qed.
Example builder_loop_split:exists g1 g2 g3,Yi guestFn_update_builder_from_tx=Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While outer_guard Ydk) (Dec(strlit "outer")One Ye8A Ytg))))).
Proof.
do 3 eexists;change(Yi guestFn_update_builder_from_tx)with YnQ;rewrite builder_entry_shape;unfold Y9s;rewrite account_scan_shape;unfold Ye8C;rewrite storage_tail_shape;reflexivity.
Qed.
Example site_marks:merge_mark Ybm=true/\prep_mark Ybm=false/\prep_mark YbB=false.
Proof. repeat split;reflexivity. Qed.
Example YkZW:excludes_site prep_mark Yxl(While outer_guard Ydk)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code {F}(p:prog 64)(s t:state 64 F):code s=Yh ->evaluate(p,s)=(None,t) ->code t=Yh.
Proof. intros C E;exact(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque Ytg Ydk excludes_site.
Lemma YkZX {F}(s u:state 64 F)p:code s=Yh ->excludes_site prep_mark Yxl p=true ->reached p s Ytg u ->False.
Proof. intros C E R;pose proof(YaU _ _(proj1 prep_scope)p s _ u C E R)as Bad;rewrite prep_marked in Bad;discriminate Bad. Qed.
Local Ltac Yh1 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkZY {F}(sys st:state 64 F):code sys=Yh ->reached Yai sys Ytg st ->exists inc b first z outer,reached Yai sys Ybm inc/\reached Ybm inc YbB b/\
Yl b=Yl inc/\reached YbB b(While outer_guard Ydk)first/\Yl first=Yl b/\
evaluate(While outer_guard Ydk,first)=(None,z) /\eval z Ye8A=Some outer/\st=set_var(strlit "outer")outer z.
Proof.
intros C R;destruct merge_cut as(Closed&Root&Bad&Only);destruct site_marks as(_&N1&N2).
destruct(Yfo _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc4 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybm)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ytg=Ybm)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkZX t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YR8 _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ytg=YbB)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yi guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbB b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yh)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkZX _ _ _ Cf YkZW In5). }
destruct(YkZU _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yh)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkZV _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkZX _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists inc,b,first,z,outer;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|exact Same]]]]]]].
Qed.
End QdJX.
Module QdJY.
Import Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz QYo QcnS QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import Qij Qag QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA Qdh Qfd Qhz QkS Qep QwC QrD QFR.
Import QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj.
Import QMJ QUC QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QGx QAx QYc QHg QaR QG Qaz Qvx Qu4 QsT QwU QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QN QT Qaf QJ Qbt QbX QaP QaT QqF Qck QbN Qay Qap Qaa Qac QdR Qda QyY QeT Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QN5 QrD QVJ QW7 Qd8 Qep QcF.
Import QEE QbA QwC Qfd QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QXz Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa Qac Qb32 QiG Qys Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QyY QeT QR5 QNU QcpL Q7k Qd3S Qcar QLZ QZn QMP QJM QaR Qd3T.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Theorem YkZZ packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->reached Ybm en YbB b ->Yl b=Yl en ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,z) ->lower<=clock z ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbR sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yas out ->reached Yas out Ybm en ->YjQJ packet sys out en b bs pl rows n bo arr) ->YdW start en bs arr ->exists tx msg fence first owns,Y7 z bs tx msg fence first owns.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YPN start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivY start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbX b hp ws item)by(change(YbX(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaE _ _ _ _ ToEn);pose proof(YaE _ _ _ _ Build);pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yivo start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivp ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YUn _ _ _ Code Route key J).
exact(YUn _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(YixE sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivq start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)YbC=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)YbC=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixA sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YI5 Inner c l ->forall p k,Private p k ->YV c l p k).
{ intros c l(q&Iq&Seg)p k Part.
destruct(Installed q Iq)as((_&Sep&_) &_).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(YixF sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX(YI5 Inner)Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yak bs tx)by(unfold Yak;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:YqS tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Yiet tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YV bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YV;lia. }
unfold YV in Gap;lia. }
set(Q:=YI5 Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YZ q c l).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(Yeg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivx sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(YixB sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Yf1J sys b(YCa sys en b AcOrigin(YFq en b Frame))Origin Pair0)as Pair.
destruct(YixG sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdK b dir(YiP c l)).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &_).
apply(Y0X en b dir(YiP c l)Frame).
exact(Yipr en dir(YiP c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:YdK b dir(Ypp Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YBt b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YV p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q&Iq&Seg).
destruct(Installed q Iq)as((_&_&Away) &_).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yze en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YGN b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ypx b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaC en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yqc en b w0 i0 Live(f_equal(@Yy _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:YaC b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(Y7C item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx).
{ intros p k J;destruct(Each p k J)as(_&q& (SpanQ&_) &Seg);destruct(SpanQ p k Seg)as(A&B&C);split;[lia|auto]. }
pose proof(Yixp sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
pose proof(Yigk(fun p k=>YdF(Ydz arr)item p k \/Q p k)input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun p k=>seed p k \/Q p k)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _ F0=>False_ind _ F0)(fun _ F0=>False_ind _ F0)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _ F0=>False_ind _ F0)U P Time ltac:(intros;exact Logic.I)ltac:(intros;exact Logic.I)ltac:(intros;exact Logic.I)ltac:(intros;exact Logic.I)Logic.I Loop)as((((X&_&Reg&_) &_) &_) &_).
exists tx,msg,fence,first;eexists;exact(proj1(proj1 Reg)).
Qed.
End QdJY.
Module QCa.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf Qa4 QeD QaN Qdg Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QdJW QAq QdJX QdJY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YkZa(z:S)outer bs tx msg fence first owns:mapped z ->Y7 z bs tx msg fence first owns ->eval z Ye8A=Some outer ->Ye7s(set_var(strlit "outer")outer z) (strlit "outer")4194304.
Proof.
intros M(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybn z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:Ybd z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct(Yg2J z hp tx _ r M Row Rdy)as((Dom&Cell) &pos&Slot&Le).
cbn[record_offset record_stride]in Dom,Cell,Le.
assert(Out:outer=ValWord(Yx r)).
{ unfold Ye8A in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yx r),pos;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|refine(N.le_trans _ _ _ Le _);vm_compute;discriminate].
Qed.
Theorem YkZb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yk0a start lower ->forall sys st,reached QG.entry_call start Yai sys ->reached Yai sys Ytg st ->lower+1<=clock st ->Ye7s st(strlit "outer")4194304.
Proof.
intros D start U P Scans sys st Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YkZY sys st(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z&outer&Route&Build&Frame&Visit&Entry&Loop&V&Same).
assert(Tz:lower+1<=clock z)by(rewrite Same in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YDr input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdW start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj6A start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQP out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(YkZZ out input ctxt s0 k sys inc b fh z bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&owns&Tabs);[|exact Before|].
{ intros o Init To;exact(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work)). }
rewrite Same;refine(YkZa z outer bs tx msg fence first owns _ Tabs V).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Visit))))as Mf.
exact(YQ _ _ _ _ Loop Mf).
Qed.
End QCa.
Module QCf.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition YEa(_:InputBlob)(_:list(stcname*struct_info))(s0:state 64 HostMemory.HostMemory)k:Prop:=let start:=set_clock k s0 in Yo6 start/\YLn start/\YjxN start.
Definition YkZc:=Eval vm_compute in match Y6J YkSj YkZJ with Some t=>t|None=>0 end.
Local Opaque YkZc YkZJ YkSj Y6J Ytg Yai YhS.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
Theorem YkZd:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->YkZC Yai sys 4194304).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root st At Ms A.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YkZb input ctxt s0(k+1)0 D U1 P1 Scans(Yf0 1 sys) (Yf0 1 st)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
 
End Facts.
End QCf.
Module Q1n.
Import Qaq QY Qae Qfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QgV QlZ Qas Qa3 QaH Qef Qeo QdB Qac QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Import Qay2 Qb5C QawC QaI Qakw Qma QbpH QDs Qck Qay3 QaH QbpJ QwU Qbng Qxm QiN QeQ Qt6 QzO Qbnq QaR Qu4 QdJW Q4J.
 
Theorem YkZe {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:code initial=Yh ->reached QG.entry_call initial YbJ s ->reached YbJ s Ygm scan ->Y7 s bs tx msg fence first owns ->Yia s tx hp outer sources ->Ykd s scan tx ->Ya scan(strlit "inner")inner ->exists row,List.In row sources/\Yx row=inner/\Yau row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(Yh4Y initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr&Addr&_).
destruct Directory as(Ts&Slot&Row0&Terminal).
destruct Snap as(Dom&Endian&Kept).
pose proof(proj2 Kept hp outer(proj1 Row0)(proj2 Slot))as Words.
pose proof(Yeq s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(YWV s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(YeJL scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(YP _ _ Code _ _ Root)as C.
destruct(YeOz YbJ initial s scan storage_outer_scan_scope Code Root At)as(y&en&done_&a&ptr&Y& (ls&rt&Call& ->) &Row&Address&Ptr&Frame).
rewrite Addr in Address;injection Address as<-;unfold Ya in Inner;rewrite Inner in Ptr;injection Ptr as<-.
pose proof(YeP3 s y tx(Yx outer)C Ts Slot Y)as Tab.
destruct(YeP8 y(strlit "outer")(strlit "i")ls rt(Yx outer)
(YP _ _ C _ _ Y)Tab Call)as(i&Arg&Ord).
assert(View:Ybd(set_locals ls(dec_clock y))hp outer).
{ apply(Ydi8 scan _ hp outer Ready);[exact(f_equal(@memaddrs 64 F)(eq_sym Frame))|exact(f_equal(@be 64 F)(eq_sym Frame))|exact(f_equal(@memory 64 F)(eq_sym Frame))]. }
destruct(Yevh _ _ hp outer i addr inner View Arg Ord Row)as(count&leaf&Count&Ix&Selected&Key&Value&_).
assert(Entry:exists count i leaf,Yan scan(Yx outer)24 count/\w2n i<w2n count/\memory scan(Yfq(array_order(table_arrays_at outer))i)=Word leaf/\memory scan(YbQ(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(YeP9(Yl scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt&ord&j&Rd&Lt&Order&V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row&Member&Place&Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
Definition inner_limit:N:=5242877.
Lemma YkZf stride:8<=stride ->YCT stride<=inner_limit.
Proof.
intro S;unfold YCT,inner_limit;change(2952790016-2701131776-88)with 251658152.
pose proof(N.Div0.div_le_mono 0 0 1);pose proof(N.div_le_compat_l 251658152 48(stride+40)ltac:(lia))as H1.
change(251658152/48)with 5242878 in H1;lia.
Qed.
End Q1n.
Module QdJZ.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa5e Qa2k Qoe QcB QUy QbM QcL Qqd Qat QbR QbH QT QN QjZ Qa3I Qw9 Qyn.
Open Scope N_scope.
 
Definition body_of(f:mlstring):prog 64:=match FLOOKUP Yh f with Some(_,(p,_))=>p|None=>Skip end.
Local Opaque Yh YmC.
Lemma YkZg {F} L f n:@Ydt F L ->@Yci F YI(body_of f)n ->@Ydt F(YafF L f n).
Proof.
intros E B g ps p sh m D P;unfold YafF in P;destruct(decide _)as[->|Ne].
- injection P as<-;unfold body_of in B;rewrite D in B;exact B.
- exact(E _ _ _ _ _ D P).
Qed.
Definition requote(L:mlstring->option N)f:=match YmC L 2(body_of f)with Some n=>YafF L f n|None=>L end.
Lemma YkZh {F} L f:@Ydt F L ->@Ydt F(requote L f).
Proof.
intro E;unfold requote;destruct(YmC _ _ _)as[n|]eqn:Q;[|exact E].
exact(YkZg _ _ _ E(YaIa _ _ E _ _ Q)).
Qed.
Local Transparent Yh YmC.
Definition YkZi:=requote(requote(YafF(YafF(YaW Yatr)(strlit "memeq")YkPb)(strlit "htab_set")YkRK)(strlit "htab_get"))(strlit "htab_union_into").
Definition YkZj:=Eval vm_compute in match YmC YkZi 2(Yi guestFn_merge_tx_into_block)with Some n=>n|None=>0 end.
Example cheap_merge_checked:YmC YkZi 2(Yi guestFn_merge_tx_into_block)=Some YkZj.
Proof. vm_compute;reflexivity. Qed.
Example cheap_bodies:body_of(strlit "memeq")=Yi guestFn_memeq/\body_of(strlit "htab_set")=Yi guestFn_htab_set.
Proof. split;vm_compute;reflexivity. Qed.
Local Opaque Yh YmC Yatr affine_prices YaW requote YafF YkRK YkPb body_of.
Lemma cheap_env {F}:@Ydt F YkZi.
Proof.
apply YkZh,YkZh,YkZg;[apply YkZg;[exact Yatu|]|].
- rewrite(proj1 cheap_bodies);exact Ya57.
- rewrite(proj2 cheap_bodies);exact YkRM.
Qed.
Theorem YkZk {F}:@Yci F YI(Yi guestFn_merge_tx_into_block)YkZj.
Proof. exact(YaIa YkZi 2 cheap_env _ _ cheap_merge_checked). Qed.
End QdJZ.
Module Q8f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ Qat QaE QcS QbM QbR QmB QbH QcB QjZ QAb Qa5h Qau Qa5c Qa5Z Qa5f Q4X Qa5i QFb QT4 Q4e QUy Qi9 QaN QU QaY QaH Qa5b Qa5g QlZ Qtb QgV QDv QE2 QJ Qaa Qtc QDR.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import finite_map.
Import QoP QasB QEw Q1n QdJZ.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition YkZl {F} root(start:state 64 F)limit:=count_at_site root start Ygm(strlit "inner")limit.
Definition YkZm:=Eval vm_compute in match YmC Yatp 0 Yit with Some n=>n|None=>0 end.
Example mapped_inner_row_checked:YmC Yatp 0 Yit=Some YkZm.
Proof. vm_compute;reflexivity. Qed.
Definition YkZn:=Eval vm_compute in Ye7r YkZm inner_limit.
Example both_inner_work_checked:Ye7r YkZm inner_limit=YkZn.
Proof. vm_compute;reflexivity. Qed.
Definition YkZo(n:N) (p:prog 64):option N:=match p with Dec key _ _ _=>if decide(key=strlit "icap")then Some n else None|_=>None end.
Definition YkZp:=Eval vm_compute in match region_quote(YkZo YkZn) (fun _ _=>None)Yatp YB2 with Some n=>n|None=>0 end.
Example both_outer_row_checked:region_quote(YkZo YkZn) (fun _ _=>None)Yatp YB2=Some YkZp.
Proof. vm_compute;reflexivity. Qed.
Example one_scan n:marked_regions(YkZo n)YB2=[(Ygm,n)].
Proof. reflexivity. Qed.
Definition YkZq row limit:=1+(YI Ye85+
(1+(YI Ye86+(1+(Ye81 row limit YB2+YI Ye83))))).
Definition YkZr:=region_quote(YkZF(YkZq YkZp 4194304))YkZG Yatp(Yi guestFn_update_builder_from_tx).
Definition YkZs:=Eval vm_compute in match YkZr with Some n=>n|None=>0 end.
Example both_builder_checked:YkZr=Some YkZs.
Proof. vm_compute;reflexivity. Qed.
Definition YFp:=6+YkZs+YkZj.
Example both_merge_checked:YmC(YbqS YkZs YkZj)0 YhS=Some YFp.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YmC region_quote marked_regions Yatp YkZs YkZj YkZp YkZn YkZm YTJ YB2 Yit YkZF YkZo counted_loop_extra.
Lemma YkZt {F}:@Y3J F Yit YkZm.
Proof. exact(Yath YTJ Yatj Yatp 0 YkZ5 _ _(f_equal snd storage_scan_checks)mapped_inner_row_checked). Qed.
Lemma YkZu {F} (s t:state 64 F)limit r k:mapped s ->Y8 s ->Ya s(strlit "j") (n2w 0) ->Ya s(strlit "icap")limit ->evaluate(Y6B,s)=(r,t) ->r<>Some TimeOut ->source_work YI Y6B s=Some k ->k<=YI Y6B+(YI Y6B+YkZm)*w2n limit.
Proof.
intros M A Zero Upper Run Good W.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l,Ye7n].
eapply(@Ye7o F Y6B s(strlit "j") (strlit "icap")Yit YkZm(@Y8 F)).
- intros;assumption.
- intros st u Map Order B;exact(Yv9 _ Yatj _(f_equal snd storage_scan_checks) (dec_clock st)u None Map Order B I).
- exact(f_equal(fun x=>fst(fst x))storage_scan_checks).
- exact(f_equal(fun x=>snd(fst x))storage_scan_checks).
- apply reached_root.
- exact M.
- exact A.
- exact Zero.
- exact Upper.
- intros st v _ Map Order _ _ _;exact(YkZt st Map Order).
- exact Run.
- exact Good.
- exact W.
Qed.
Lemma YkZv {F} (s t:state 64 F)limit r k:mapped s ->Y8 s ->Ye7s s(strlit "inner")limit ->evaluate(Ygm,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ygm s=Some k ->k<=Ye7r YkZm limit.
Proof.
intros M A(tab&pos&Inner&Slot&Count).
unfold Ye7r;rewrite storage_scan_shape,<-N.add_assoc.
eapply Yq4;intros v V u o h.
pose proof(YN8 _ _ _ _ _ Inner Slot V)as ->.
eapply Yq4;intros z Z finish res j;cbn[eval]in Z;injection Z as<-;intros Run Good Work.
assert(J:Ya(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s)) (strlit "j") (n2w 0)).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(U:Ya(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s)) (strlit "icap")pos).
{ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity. }
pose proof(YkZu(set_var(strlit "j") (ValWord(n2w 0)) (set_var(strlit "icap") (ValWord pos)s))_ _ _ _ M A J U Run Good Work)as C.
eapply N.le_trans;[exact C|apply N.add_le_mono_l,N.mul_le_mono_l,Count].
Qed.
Lemma YkZw {F} root(start:state 64 F):YkZl root start inner_limit ->YBK(YM4 root start)YB2 YkZp.
Proof.
intros Tables;refine(Y31(YkZo YkZn) (fun _ _=>None)Yatp(YM4 root start) (arena_check YTJ)_(YkZK root start)_ _ _ _ both_outer_row_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S M A Step)].
- apply YTQ;intros p j H;rewrite one_scan in H;destruct H as[E|[]];injection E as<- <-.
intros st r t k[R A]M Run Good W;rewrite<-both_inner_work_checked;exact(YkZv st t inner_limit r k M A(Tables _ R M A)Run Good W).
- apply Yatg;[discriminate|exact(f_equal(fun x=>snd(snd x))builder_outer_controls)].
Qed.
Lemma YkZx {F} root(start:state 64 F)row limit:YBK(YM4 root start)YB2 row ->YkZC root start limit ->YBK(YM4 root start)Ytg(YkZq row limit).
Proof.
intros Row Tables s r t k[R A]M;destruct(Tables _ R M A)as(tab&pos&Outer&Slot&Count).
rewrite prep_shape in R|-*;unfold YkZq;apply Yc2G;intros v V C.
pose proof(YN8 _ _ _ _ _ Outer Slot V)as ->.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ C))as AfterCount.
apply Yc2G;intros z Z J;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ AfterCount(seq_right_run _ _ _ _ J))as BeforeLoop.
apply(@Ye82 F root start _ YB2 Ye83 pos row(YI Ye83)limit).
- exact(f_equal snd builder_outer_controls).
- exact Row.
- exact(Ye89 _ _).
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Theorem YkZy {F} root(start:state 64 F):YkZC root start 4194304 ->YkZl root start inner_limit ->YBK(YM4 root start) (Yi guestFn_update_builder_from_tx)YkZs.
Proof.
intros Tables Inner;refine(Y31(YkZF(YkZq YkZp 4194304))YkZG Yatp(YM4 root start) (arena_check YTJ)_(YkZK root start)_ _ _ _ both_builder_checked).
- intros a s b u S M[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S M A Step)].
- apply YTQ;intros p j H;rewrite one_region in H;destruct H as[E|[]];injection E as<- <-;exact(YkZx root start YkZp 4194304(YkZw root start Inner)Tables).
- apply Yatg;[|exact(f_equal fst incorporation_arena_checks)].
intros g b Safe extra L s r t k[_ A]M;exact(Yath YTJ Yatj Yatp 2 YkZ5(While g b)_ Safe(YkZN _ _ _ _ _ L)s M A r t k).
Qed.
Lemma YkZz {F} (valid:prog 64 ->state 64 F ->Prop)b:YBK valid(Yi guestFn_update_builder_from_tx)b ->YaN1 valid(YbqS b YkZj).
Proof.
intros B f ps p sh n L Q;unfold YbqS in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yh(strlit "update_builder_from_tx")=Some([],(Yi guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact B.
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yh(strlit "merge_tx_into_block")=Some([],(Yi guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;intros s r t k _ M;exact(@YkZk F s r t k M).
Qed.
Theorem Yka0 {F} root(start:state 64 F):YkZC root start 4194304 ->YkZl root start inner_limit ->YBK(YM4 root start)YhS YFp.
Proof.
intros Tables Inner;refine(@QJ.YaN4 F(YM4 root start) (arena_check YTJ)_(counted_loop_extra(YbqS YkZs YkZj)0)_(YkZz _ _(YkZy root start Tables Inner))YhS _ _ both_merge_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Yate F YTJ _ _ _ _ Yatj S Ms A Step)].
- apply Yatg;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YaED _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End Q8f.
Module QdJa.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qah QcD QJ QT QN.
Open Scope N_scope.
Import Qaf Qfw Qew Qax.
Import Ast.
Local Opaque Yh evaluate.
 
Section Timed.
Context {F:Type} (lower:N) (root:prog 64) (start:state 64 F) (P:state 64 F ->Prop).
Definition timed_frame p:=forall s t r,reached root start p s ->evaluate(p,s)=(r,t) ->YYf r ->lower<=clock t ->P(Yl s) ->P(Yl t).
Definition Yka1 allow:=forall f(vs:list(panSem.v 64))p ls rt,allow f=true ->lookup_code Yh f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->P(Yl s) ->P(Yl t).
Hypothesis Code:code start=Yh.
Lemma timed_frame_loop g b:timed_frame b ->timed_frame(While g b).
Proof.
intros Body s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r R E Good Cut Initial;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
destruct(negb _)eqn:Z;[|injection E as<- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;exact Initial|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B.
pose proof(Body _ _ _(reached_child _ _ _ _ _ _ R(while_body_run _ _ _ _ G Nz C))B)as D.
pose proof(evaluate_clock _ _ _ _ B)as L;change(clock u<=clock s-1)in L.
destruct o as[[]|];try solve[injection E as<- <-;first[exact(D I Cut Initial)|exact(D Good Cut Initial)]].
all:refine(IH(clock u)ltac:(lia)u eq_refl t r _ E Good Cut(D I ltac:(pose proof(evaluate_clock _ _ _ _ E);lia)Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_timed_frame special allow:Yka1 allow ->
(forall p,special p=true ->timed_frame p) ->forall p,checked_frame_control special allow p=true ->timed_frame p.
Proof.
intros Env Special p;induction p;cbn[checked_frame_control];intros Q;match type of Q with context[if special ?cmd then _ else _]=>destruct(special cmd)eqn:Sp;[exact(Special cmd Sp)|]end;try discriminate Q;try solve[apply timed_frame_loop,IHp,Q].
all:intros st t r R E Good Cut Initial;pose proof(YP _ _ Code _ _ R)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;exact Initial.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;exact Initial];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;exact Initial].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V S))B Good Cut Initial).
- destruct v;try discriminate Q;destruct(eval st e);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact Initial.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o u]eqn:L.
pose proof(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))L)as D.
destruct o;[injection E as<- <-;exact(D Good Cut Initial)|];apply(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))E Good Cut);exact(D I ltac:(pose proof(evaluate_clock _ _ _ _ E);lia)Initial).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;exact Initial].
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ p1 p2 _ _ G))as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good Cut Initial)|exact(IHp2 B _ _ _ BR E Good Cut Initial)].
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Initial].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
all:destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:B.
all:destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ _ _ _ _ Q L _ _ v(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Entry))B)as D.
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact(D Cut Initial).
- apply Bool.andb_true_iff in Q as[A B].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|injection E as<- <-;exact Initial].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact Initial].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:Run.
destruct o as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Env _ _ _ _ _ A L _ _ v(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Entry))Run)as D.
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(D Cut Initial)];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as<- <-.
exact(IHp B _ _ _(reached_child _ _ _ _ _ _ R(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T))Body Good Cut(D ltac:(pose proof(evaluate_clock _ _ _ _ Body)as BC;change(clock z<=clock u)in BC;first[change(lower<=clock z)in Cut|idtac];lia)Initial)).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;exact Initial];destruct(_&&_)%bool;injection E as<- <-;exact Initial.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;exact Initial.
Qed.
End Timed.
Lemma Yka2 {F}(s:state 64 F):clock(dec_clock s)<=clock s.
Proof. change(clock s-1<=clock s);lia. Qed.
Lemma Yka3 {F} ls(s:state 64 F):clock(set_locals ls(dec_clock s))<=clock s.
Proof. change(clock s-1<=clock s);lia. Qed.
Section Reach.
Context {F:Type} (lower:N) (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(YaG mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yh.
Hypothesis Calls:Yka1 lower root start P allow.
Hypothesis Special:forall p,mark p=true ->timed_frame lower root start P p.
Hypothesis Inside:forall p s q u,mark p=true ->reached root start p s ->child_run p s q u ->excludes_site mark closure q=true.
Local Abbreviation check:= (checked_frame_control mark allow).
 
Lemma Yka4 target s:check root=true ->P(Yl start) ->reached root start target s ->mark target=true ->lower<=clock s ->P(Yl s).
Proof.
intros Checked Initial Reach Observe.
pose proof(checked_timed_frame lower root start P Code mark allow Calls Special)as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true/\ (lower<=clock s ->P(Yl s)))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YP _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YDu _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exact(Inside p x q y Mk Visit Step)|].
destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;tauto.
- left;eapply Yer;[exact Table|exact C|eassumption|apply Subs].
destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply Yer;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(Yka2 _))).
- right;split;[cbn[checked_frame_control];rewrite Mk;exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(Yka2 _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs&Args&Look&Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(Yka3 _ _))))). }
intro Cut;destruct Path as[Closed|[_ Safe]];[pose proof(YaU _ _ Table target s target s(YP _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact(Safe Cut)].
Qed.
End Reach.
End QdJa.
Module QdJb.
Import QcuP QDd.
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
Import Qayu QaA Qc30 QbT Qc4j Qc4n QeE Qar QgV Qob QT Qc4h QbF Qan QIM Qaj QgT QfG Qx2 Qb69 Qc3Y QQ Qa6 QmA QAM Qcz Qab Qai QJ Qac Qcua Qcar QLZ Qcas Qdo Qcat QjH Qaa QaR Q1i Qaq QG Qaz Qvx QzK QyD QwU QfJ QsS Qck QbN Qbng Qc4i QMm.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
 
 
 
Import QdJa.
Theorem Yka5(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->Yby u msg in
let Carry:=fun u=>Ykc b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\YbA u msg) /\YnH b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnH x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->Y4Z bs buf p k) ->WarmAt b ->Carry b ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,mid) ->Inv mid/\(YcG b bs ->YcG mid bs) /\WarmAt mid/\Carry mid/\Ykd b mid tx/\account_snapshot b mid bs tx/\Yoh b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a).
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed AV AE AL.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yak bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yh3z u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;exact(proj1(proj2(Above p l S))). }
refine(Yigk reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcG b bs ->YcG u bs) /\WarmAt u/\Carry u/\Ykd b u tx/\account_snapshot b u bs tx/\Yoh b bs bo arr tx buf lo u/\(forall a,YB tx 72 a ->memory u a=memory b a))D Base Root Sys Build AV AE KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YUv b tx)(conj(Yjd b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))AL).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(Ynp u v bs E(Link R))|];split;[intros Eq Fit;change(Yby(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YDG b u v tx E Snap)|];split;[exact(YdX b u v bs tx E Emp)|];split;[split;[exact(YMe u v bs tx buf arr E C1)|split;[exact(YpT u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yeg x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhVa start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build(Yn _ _ _ _ _ _ Xr At)Ex Msg(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(Yeay x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yigm start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YiPi reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(Yigq reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(Yigs reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YIs b u z _ _ tx Snap Ex Outer)|].
split;[exact(Ych b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhUB start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbC=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbC=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YXj reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(Yzv(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YXj reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yeg x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YMe(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(Ynp fin _ bs(Id fin)).
exact(YhVj input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align(YnT(Yl caller)u msg eq_refl Sc) (Ynp(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(Yigr reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap(Yeg x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(Yby fin msg);exact(Yigo reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnT(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov(conj RegU(conj SpanU(conj SepU(conj eq_refl(YDg u u eq_refl)))))Align(YnT(Yl caller)u msg eq_refl Sc)(YpT(Yl caller)u bs _ eq_refl C2)K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YPf u fin tx/\account_snapshot u fin bs tx) /\Yj2(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDG b fin _ tx(Id fin)).
exact(YIs b u fin _ _ tx(YDG b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdX b fin _ bs tx(Id fin)(Ych b u fin bs tx(YdX b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YMe fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPk reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnT(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(Yigp reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(YXj reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(Yo7 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
apply(Ynp fin _ bs(Id fin)).
exact(YhVc u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Ynp(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(Yby fin msg).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YXj reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzv(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YXj reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yign reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct(Yo7 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhVY u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su(YpT(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YPf u fin tx/\account_snapshot u fin bs tx) /\Yj2(Yl fin)bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YDG b fin _ tx(Id fin)).
exact(YIs b u fin _ _ tx(YDG b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(YdX b fin _ bs tx(Id fin)(Ych b u fin bs tx(YdX b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YXj reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yzv(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YXj reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YMe(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YMe fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiPj reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.
Theorem Yka6(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):let Carry:=fun u=>Ykc b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\YbA u msg) /\YnH b u tx/\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnH x u tx/\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->Yby b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,mid) ->Inv mid/\(YcG b bs ->YcG mid bs) /\Yby mid msg/\Carry mid/\Ykd b mid tx/\account_snapshot b mid bs tx/\Yoh b bs bo arr tx buf lo mid/\(forall a,YB tx 72 a ->memory mid a=memory b a).
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed AV AE AL.
assert(Above:forall p k,sources p k ->Y4Z bs buf p k).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);unfold Y4Z;lia. }
destruct(Yka5 reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed AV AE AL)as(At&Link&Order&Rest).
exact(conj At(conj Link(conj(Order eq_refl Fit)Rest))).
Qed.
End QdJb.
Module QdJc.
Import QcuP QSi Qdo QDd QMP QzW QzL QiG QBH QwU QgT Q1i QIM Qcan QHg Qij Qag QU Qaq QaM Qcap Qpp QfM Qbf QsL.
Import HostMemory.
Import Qah QuM Qu4 Qd6 QsD Qas Qcao QsT Qqw QcaB Qr4 Qac Qxl QK9.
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
Import QaA QcI Qfo Qxf QbT QeE Qar QgV Qep QT QbF Qan Qcub QfG QLZ Qcav Qa6 QmA QAM Qcz Qai Qaf QJ Qb8 Qb9 Qfm Qcaw QGx Qnp Qcax Qcay QLD Qpf QjH Qaa QN QG Qaz Qvx Qkm QyD QsS Qck QbN Qae Qcj Qcaz Qcb1 QaR QBn.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
 
Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:=forall p k,Y4Z bs buf p k ->Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).
Import QdJb.
Theorem Yka7 input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop)
(Included:forall p k,original p k ->seed p k)
(HighSubset:forall p k,YdF(Ydz arr)item p k ->reserve p k):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->YEr item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,mid) ->reached YbB b YbJ mid ->let High:=YdF(Ydz arr)item in
prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\
account_snapshot b mid bs tx/\Ykd b mid tx/\
YbA mid msg/\YnH b mid tx/\
(YcG b bs ->YcG mid bs) /\
Yoh b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
(forall a,YQX ws bs a ->memory mid a=memory b a) /\
Yb9(YdF(Ydz arr)item)b mid/\
(forall p k,YdF(Ydz arr)item p k ->Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)) /\
Y7 mid bs tx msg fence first High/\
exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydn mid bs tx buf arr msg owns X/\
exists hp0 outer sources hp old fresh warm,Yo tailfin hp0/\Yia tailfin tx hp0 outer sources/\
YhN tailfin hp0 sources(Ydp sources) /\
(forall w q,YaC en w q ->Yaw(Ydp sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) /\
Ygq tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall row,List.In row sources ->Yau row=32 ->Yaw(YGq(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\
Yia mid tx hp0 outer sources/\
((forall row,List.In row sources ->Yau row=32 ->w2n packet+96<=w2n(Yx row)) /\
(forall p k,Ydp sources p k ->original p k) /\
Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence)
(Ydp sources) /\
Yby mid msg/\
YhN mid hp0 sources(Ydp sources) /\
YhN mid hp0 sources X) /\
Yg9 mid ws bs pl(Ydz arr)High item/\
(forall p k,High p k ->YMb buf tx packet p k) /\
Y4h(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\
(88<=w2n pl ->(forall p k,High p k ->seed p k) ->Y4i(Ydz arr)mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands(ReadEntry&ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
assert(AtBuild:forall w q,YaC en w q ->YaC b w q).
{ intros w q Q;exact(Yqc en b w q Q(f_equal(@Yy HostMemory.HostMemory)Frame)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:Ykw b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w&q&Gaps&Placed&Cache&Group).
exists w,q;exact(conj Gaps(conj(Yoi en b w bs Frame Placed)(conj(AtBuild w q Cache)
(YuU en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(Yhcl en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(Yif9 bs buf item arr ltac:(unfold lo in L;change(w2n YG)with 2701132496 in L;lia)Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(Yigu input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor
D Root(Yn _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range&Selected&Words).
assert(C:code en=Yh)by exact(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop),
(forall c l,pieces c l ->c=p/\l=k/\Y4Z bs buf c l) ->Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces ->
(account_snapshot b mid bs tx/\Ykd b mid tx/\YbA mid msg/\YnH b mid tx/\
(YcG b bs ->YcG mid bs) /\Yoh b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQX ws bs a ->memory mid a=memory b a) /\
Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(Yka5 reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(YQX ws bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Parts c l J)as(-> & -> &_);lia)
(fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed AV AE AL)as(((AtMid&SepAt) &Desc&Keep) &Linked&_&Next&Snapshot&StableB&CarryAt&TxAt).
split;[do 8(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l(-> & ->);auto. }
assert(One:forall p k(pieces:word 64->N->Prop),YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ ps rs zs=>Ycx ps rs zs p k) ->
(forall c l,pieces c l ->c=p/\l=k/\YdF(Ydz arr)item c l/\Y4Z bs buf c l) ->
(account_snapshot b mid bs tx/\Ykd b mid tx/\YbA mid msg/\YnH b mid tx/\
(YcG b bs ->YcG mid bs) /\Yoh b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQX ws bs a ->memory mid a=memory b a) /\
Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_&hp&ps&rs&zs&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_&Scratch&_).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Ya8 b top hp ix index(YaQ b top ix R)
(YaQ b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(Yigv b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)as(_&Rt&_&Apart).
assert(Seed:Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(Yej b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> &_&Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx/\Ykd b mid tx/\YbA mid msg/\YnH b mid tx/\
(YcG b bs ->YcG mid bs) /\Yoh b bs bo arr tx buf lo mid/\
(forall a,YB tx 72 a ->memory mid a=memory b a) /\
Tables mid/\forall a,YQX ws bs a ->memory mid a=memory b a).
{ destruct Init as(X&_& (R&_) &_).
destruct R as(T&hp&ps&rs&zs&old&fresh&ix&Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&Heat) &_) &IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB&Snapshot&SepAt&Desc&Linked&CarryAt&TxAt& (Y&Ext&RegY&WorkY) &Keep).
do 8(split;[assumption|]).
assert(All:forall p k,YdF(Ydz arr)item p k ->Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(Yhcj b dir ws item Zones Live p k(proj1 J))as Buff.
destruct Init as(X&_& (R&_) &_).
assert(Span:88<=w2n p/\24<=k/\forall h,Yo b h ->w2n p+k<=w2n h).
{ destruct Live as(h&H&_&_&BaseW&_&_&_&Older&Ready).
pose proof(YIN b h item p k(YaQ b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia. }
pose proof(Qcax.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns p k ws item(Yeg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)Layout Live(proj1 J)Span Buff)as S.
assert(Side:Y4Z bs buf p k)by(unfold Y4Z;lia).
refine(proj2(One p k(fun c l=>c=p/\l=k)S _)).
intros c l(-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(Yih6 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High(proj1 RegY) (fun p l Q=>proj1 Q)All)as(Runtime&Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0&outer&sources&hp&old&fresh&warm&SeedParts&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(Yieu tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB&RowsB).
pose proof(proj1(proj1 RegY))as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
split;[exact(YMf b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|split;[intros p k J;exact(proj2(SeedParts p k)(or_intror J))|]].
assert(Packet:Ymf b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)).
{ destruct Init as(X&_& ((T&h&ps&rs&zs&os&fs&ix&Facts) &_) &_).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&_) &_) &IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(Yies tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources
SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside&Seed).
pose proof SourcePub as((h&_&_&_&H&_&_&_&_&MF&Fst&Limit&_) &_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yka6 reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(YQX ws bs)seed(w2n h0-w2n fence) (Ydp sources)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
ltac:(intros c l J;destruct(Inside c l J);lia)Warm ltac:(lia)Seed AV AE AL)as(_&_&OrderMid&Next&_).
refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold YV;lia)).
split.
- exact(proj2(Yiev b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid(fun _ _ J=>J)Saved)).
- exact(proj2(Yiev b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part))))Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(Yigi input ctxt s0 fuel lower out pl YbB b ws item D U P Root _ PLName(Yn _ _ _ _ _ _ Sys Build)Live).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ AL);pose proof(YaE _ _ _ _ AV);lia. }
destruct Owner as(w&q&_&Place&Cache&Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_&_&_&_&_&_&_&_&TF&FM&_).
destruct(YiQ7 b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n YG)with 2701132496 in L;lia)Order ltac:(lia)ltac:(lia)Live Place(proj1(Bands ws item LiveEntry)))as(Data&Out).
assert(MidData:Yg9 mid ws bs pl(Ydz arr)High item).
{ refine(YiQ8 b mid ws bs pl(Ydz arr)High item Live(YbD _ _ _ _ Site)(QsL.reached_byte_order _ _ _ _ Site)_ _(Yigj b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->YMb buf tx packet p k).
{ refine(Yigb bs arr buf tx packet(Ydz arr)item _(proj1(Bands ws item LiveEntry))Slabs).
unfold lo in L;change(w2n YG)with 2701132496 in L.
rewrite YiQ6 by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:Yxp mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY)hp1 ix P1 G1 R1 c len S1)as(A1&B1&C1&D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(Yigt b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ydz arr)Y sources item All Narrow(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J))Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(Yigh(Ydz arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
Y sources ws item PlLow _(fun p k J=>Ext p k(SeedHigh p k J))MidData Band Ready).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof(YP _ _ C _ _ Build)as Cb0.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)YbB b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.
End QdJc.
Module QdJd.
Import QlZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QgV Qjw Qck Qou QdR Qac Qfw Qew Qaf QN QT QJ Qaa.
Import Qaxh Qaxy Qaxx.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaxh Qjw QgV Qaxx Qaxy QlZ QaE1 Qew Qaf Qac QN QJ Qax Qc4B Qc4D QUK QG QdJa.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Lemma Yka8 f:Ywh YeNy f=true ->YQu f=true.
Proof.
intro H;apply existsb_exists in H as(name&Entry&Eq);apply bool_decide_spec in Eq;subst f.
cbn[YeNy List.In]in Entry;repeat(destruct Entry as[<-|Entry];[vm_compute;reflexivity|]);contradiction.
Qed.
Lemma Yka9 {F} lower root(start:state 64 F)P:code start=Yh ->Yka1 lower root start P(Ywh YeNy).
Proof.
intros Code f vs cmd ls rt Read Lookup on off result At Exec Cut Kept.
unfold Ywh in Read;apply existsb_exists in Read as(name&Listed&Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yi guestFn_htab_item).
exact(YHK(Yi guestFn_htab_item)eq_refl on off _(YP _ _ Code _ _ At)Exec).
- lookup_merge_table_body Lookup(Yi guestFn_u256_eq).
exact(YHK(Yi guestFn_u256_eq)eq_refl on off _(YP _ _ Code _ _ At)Exec).
Qed.
Lemma YkaA {F} lower root(start:state 64 F)P:code start=Yh ->Yka1 lower root start P(Ywh YeNx) ->Yka1 lower root start P YeNz.
Proof.
intros Code Writes f vs cmd ls rt IsCall Lookup;unfold YeNz in IsCall.
apply Bool.orb_true_iff in IsCall as[Read|Write];[exact(Yka9 lower root start P Code f vs cmd ls rt Read Lookup)|exact(Writes f vs cmd ls rt Write Lookup)].
Qed.
Lemma YkaB {F} lower root(start:state 64 F)P key sh exp body:timed_frame lower root start P body ->timed_frame lower root start P(Dec key sh exp body).
Proof.
intros Body s t r At Run Good Cut Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as<- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as<- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as<- <-.
exact(Body _ _ _(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H))E Good Cut Inv).
Qed.
Theorem YkaC {F} lower(inner:state 64 F)P:code inner=Yh ->
(forall x,reached Ygm inner Yit x ->P(Yl x) ->Yka1 lower Yit x P(Ywh YeNx)) ->timed_frame lower Ygm inner P Ygm.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply YkaB,YkaB,timed_frame_loop.
intros x t r At Run Good Cut Inv;pose proof(YP _ _ Code _ _ At)as C.
refine(checked_timed_frame lower Yit x P C(fun _=>false)YeNz(YkaA lower Yit x P C(Writes x At Inv))_
Yit _ x t r(reached_root _ _)Run Good Cut Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
Definition scan_rest:prog 64:=match Ygm with Dec _ _ _ q=>q|_=>Skip end.
Example scan_rest_checked:forallb(YaG YeOt YQu)(functions guestAst)=true/\excludes_site YeOt YQu scan_rest=true/\
YeOt Ygm=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_dec:Ygm=match Ygm with Dec k sh e _=>Dec k sh e scan_rest|_=>Skip end.
Proof. reflexivity. Qed.
Theorem YkaD {F} lower(initial s:state 64 F)P:code initial=Yh ->reached QG.entry_call initial YbJ s ->
(forall inner,reached YbJ s Ygm inner ->P(Yl inner) ->timed_frame lower Ygm inner P Ygm) ->P(Yl s) ->forall inner,reached YbJ s Ygm inner ->lower<=clock inner ->P(Yl inner).
Proof.
intros Code Root Inner Start x At Cut;pose proof(YP _ _ Code _ _ Root)as C.
destruct scan_rest_checked as(Table&Rest&Mark).
refine(Yka4 lower YeOt(Ywh YeNy)YQu YbJ s P Table _ C(Yka9 lower YbJ s P C)_ _ Ygm x(proj1 checked_storage_scan_scopes)Start At Mark Cut).
- exact Yka8.
- intros p Mp inner t r Ai Run Good Cu Pin.
pose proof(YeP1 initial inner p Code(Yn _ _ _ _ _ _ Root Ai)Mp)as Eq;subst p.
exact(Inner inner Ai Pin inner t r(reached_root _ _)Run Good Cu Pin).
- intros p y q u Mp Ai Step.
pose proof(YeP1 initial y p Code(Yn _ _ _ _ _ _ Root Ai)Mp)as Eq;subst p.
rewrite scan_dec in Step;inversion Step;subst;exact Rest.
Qed.
End QdJd.
Module QdJe.
Import QcbI QS2 QBa.
 
Import list.
Import pan_commonProps.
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
Import QaA QTT QHn Qc8m Qbd QbP QeE Qc3w Qar Qjw Qaxh QA8 QgV QY QT Qag Qb7A QU Qav QbF Qan QZ QIM Qaj QgT QfG Qx2 Qb69 QDs Qc47 Qc3x Qc48 QboE QboG Qc49 Qyz Qbnq QQ QmA Qa9 Qc4T Qai QdB Qbs Qaf QJ QaV Qac Qb9 QcbI QHg QgF QjH Qn0 Qard Qew Qay3 Qaa QaI QN Qaq Qas QG QAx Qaz Qvx Qc4F Qaxi Qaxw Qkm QyD QboF Qaxn Qc4A QbpJ Qc4C Qu4 QsT Qc4B QwU Qc4D Qc8s QlZ Qc8q Qc4W Qr7 QsS Qae Qcj QUp Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qcun QdJa QdJd.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb9 X u v ->Tables X u ->Tables X v ->Ydn u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->YjJ7 cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbJ scan Ygm inner ->Inv inner ->reached Ygm inner Yit x ->Inv x ->reached Yit x(Yi guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Ydn s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Yb6 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->forall inner,reached YbJ scan Ygm inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index y Ay Cy.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(Y3m u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yzv u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YnT u v msg E Sep).
- exact(conj(Yvr baseline u v tx wanted Obs(YHf u v tx wanted E))(YDG scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbJ scan Ygm inner ->Inv(Yl inner) ->timed_frame lower Ygm inner Inv Ygm).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh4Y initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YkaC lower inner Inv(YP _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Ywh,YeNx in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh4X scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct Qaxw.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhUs initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaxi.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YePB initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhUt initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhUq s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer/\Yh6 s outer key)by(exists outer;auto).
destruct(YhUo initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc47.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjJ7 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjJ8 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcq initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhUp initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc48.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yar _ _ Checked(_,s)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YjJ7 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YjJ8 cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhcr initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(Yvr baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIs scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl y)y(eq_sym(Id y))).
exact(YkaD lower initial scan Inv(proj1 M)Root Calls(Frames scan _(Id scan)AtStart)y Ay Cy).
Qed.
Import list.
Import pan_commonProps.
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
Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>YhN u hp sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\YWQ cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbJ scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yh(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached YbJ scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynq s tx a) ->Inv t) ->forall inner,reached YbJ scan Ygm inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YS3 u v hp sources X E R)|split;[exact(YWd u v bs bo buf _ E P)|split;[exact(conj(YhdA scan u v bs tx sources E St)(YE5 scan u v bs tx Mark(YLZ u v bs tx E)))|]]].
split;[intro Seed;exact(Yh5r u v msg E(Hdr Seed))|split;[exact(conj(YjJ6 cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Ynp u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YMe u v bs tx buf arr E Q)|split;[exact(YpT u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(YgJJ u v hp sources X R D B W)|split].
+refine(YhUe u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YE5 scan u v bs tx Mark _).
exact(YiPF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhd9 scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh5u u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhcx u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhVG u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf1h u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhVF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YB in G.
rewrite(W _ _ y Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhUz initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yh(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
 
 
Import QcnA QcnB QcnF Qb8 QY Qpp QbT QuU QTm QcbI QS2 QBa.
Import list.
Import pan_commonProps.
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
Import QaA QTT QHn Qc8m Qbd QbP QeE Qc3w Qar Qjw Qaxh QA8 QgV QY QT Qag Qb7A QU Qav QbF Qan QZ QIM Qaj QgT QfG Qx2 Qb69 QDs Qc47 Qc3x Qc48 QboE QboG Qc49 Qyz Qbnq QQ QmA Qa9 Qc4T Qai QdB Qbs Qaf QJ QaV Qac Qb9 QcbI QHg QgF QjH Qn0 Qard Qew Qay3 Qaa QaI QN Qaq Qas QG QAx Qaz Qvx Qc4F Qaxi Qaxw Qkm QyD QboF Qaxn Qc4A QbpJ Qc4C Qu4 QsT Qc4B QwU Qc4D Qc8s QlZ Qc8q Qc4W Qr7 QsS Qae Qcj QUp Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum.
Open Scope N_scope.
Import list.
Import pan_commonProps.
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
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import QcuQ.
 
Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\YWQ cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals scan)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbJ scan(Yi guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yi guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Ydn s bs tx buf arr msg owns X ->YWQ cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YWQ cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources watched) ->forall inner,reached YbJ scan Ygm inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)YbC=Some(ValWord buf))by(rewrite(proj2(Yal _ _(proj1 builder_key_checks)YbJ scan _ _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh2H s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yc6(YE bs)arr).
set(extra:=fun b len=>(Ydp sources b len \/YQg bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaR s bs)(block_rows++[YaF])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybd s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yhx s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->Yor s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->Yau ix=60 ->YaB s hp ix ->
(forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\
(forall b len,extra b len ->YV b len buf 64) /\Yaw extra r/\Yaw extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya8 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yj s bs 72=Word(Yx r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc6;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc6;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(YRp s hu ix Ready c w Sg)as Up;left;unfold Yc6;lia. }
destruct(YiyF input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgJK s t hp0 sources X(YgY s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh28 t bs bo buf extra(Ydp sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh2F s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YB,Yc6;lia. }
assert(WyT:forall y:word 64,YB(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YB in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YB;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YB tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Yb9(YQg bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVg t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YgY s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaR t bs)block_rows os0).
{ apply(Y33 s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh2D);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybd t hpt r).
{ intros r I;apply(Yh2E s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeZ t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YsJ t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya8 t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj t bs 72=Word(Yx r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YE5 scan s t bs tx Mark _).
exact(YiyG input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:YqK scan t bs tx sources).
{ refine(Yhd8 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Yby scan msg ->YmA t msg).
{ intro Seed.
refine(Yh3B s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh5t s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcG bentry bs ->YcG t bs).
{ intro InitialIndex.
pose proof(YiyK input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(Yvq s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(YgY s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(Yvr baseline s t tx wanted Obs Observed)(YIs scan s t _ _ tx Snap E Outer))).
Qed.
End QdJe.
Module QdJf.
Import QSQ Qfo Qkm Qas QBa.
Import list.
Import pan_commonProps.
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
Import QaA QHn Qboh QeE Qar QA8 QgV QT Qag QbF Qan QIM Qaj QgT QfG Qx2 Qyz QQ Qa6 QmA Qai Qaf QJ QcbA QS2 QUp QHg Qaa QN Qaq QG QAx Qne Qaz Qvx Qaxw Qu4 QsT QwU QfJ QdX QVT Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Q7K Qcmw.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yh guestAst evaluate.
Import QaV Qcn2 Qcun Qcuk Qb8 QY Qpp QbT QuU QTm QSQ Qfo Qkm Qas QBa.
Import list.
Import pan_commonProps.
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
Import QaA QHn Qboh QeE Qar QA8 QgV QT Qag QbF Qan QIM Qaj QgT QfG Qx2 Qyz QQ Qa6 QmA Qai Qaf QJ QcbA QS2 QUp QHg Qaa QN Qaq QG QAx Qne Qaz Qvx Qaxw Qu4 QsT QwU QfJ QdX QVT Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Q7K Qcmw.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QcuQ.
 
Import QlZ Qcun QdJe.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\YWQ cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ baseline u tx wanted/\Ykd scan u tx in
FLOOKUP(globals scan)YbC=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yak bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yby scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Yba start w) ->forall inner,reached YbJ scan Ygm inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YeOm start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)YbJ scan _ _(YP _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh3D start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(Yiy3 cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YjJ4 cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QdJf.
Module QdJg.
Import QSQ QS2 QWz QUp QVT Qkm QBa.
Import list.
Import pan_commonProps.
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
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QT QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QJ Qac QGx QAx QYc QHg QaR QN Qaq QG Qaz Qvx Qu4 QsT QwU QfJ QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QY QaQ QaI QU Qae QVW Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Qcuo Q7K.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yh guestAst evaluate.
Import Qcuo Qb8 QY Qpp QbT QuU QTm QSQ QS2 QWz QUp QVT Qkm QBa.
Import list.
Import pan_commonProps.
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
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QT QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QJ Qac QGx QAx QYc QHg QaR QN Qaq QG Qaz Qvx Qu4 QsT QwU QfJ QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QY QaQ QaI QU Qae QVW Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Qcuo Q7K.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QcuQ.
 
Import QlZ Qcun QdJf.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yas)sys ->reached(Yas)sys YbJ scan ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let cut:=Ydz arr in
let wanted:=scan_words start pl bo in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\(YqK scan u bs tx sources/\mark_step scan u bs tx) /\(Yby scan msg ->YmA u msg) /\YWQ cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcG bentry bs ->YcG u bs) /\(Yoh bentry bs bo arr tx buf wlo u/\(forall a,YB tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\YmQ scan u tx wanted/\Ykd scan u tx in
FLOOKUP(globals scan)YbC=Some(ValWord buf) ->forall reserve X,Yr9 reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn scan bs tx buf arr msg owns X ->YhN scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Ydp sources b n) ->
(forall p k,Ydp sources p k ->w2n fence<=w2n p) ->Y4i cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcG bentry bs ->YcG scan bs) ->Yoh bentry bs bo arr tx buf wlo scan ->
(forall a,YB tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->Yia scan tx hp0 outer sources ->Yak bs tx ->w2n(YE bs)+52<=w2n bo ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yby scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Yba start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->
(forall p k,watched p k ->X p k) ->
(forall item,Yg9 scan ws bs pl cut X item ->YjIt scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->forall inner,reached YbJ scan Ygm inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YiPP scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y4x scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yx ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yihs scan bs tx msg fence first bo buf dir owns(Ydp sources)Rt Span Before Hi Above)as Peers.
pose proof(YhdB scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Yby scan msg ->YmA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh5s scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YWQ cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YLZ scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YHf scan scan tx wanted eq_refl)(YUv scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply YiQ6;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End QdJg.
Module QdJh.
Import QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import Qij Qag Qaf Qaa QIk QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA QnM Qdh Qfd Qhz QkS Qep QwC QrD QFR QOr Qsj QDu Qdo.
Import QDd.
Import QZ QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS Qck QbN QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby Qxf QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj QMo Qls QMJ QUC QVK QAM QfO QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT Qkm QBa QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QT QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QJ Qac QGx QAx QYc QHg QaR QN Qaq QG Qaz Qvx Qu4 QsT QwU QfJ QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QY QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QTm QdD.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
 
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYo QcuP QcuQ Qcuc Qcuf Qcud Qcug Qcuh Qcui Qcue Qcuj Qcuk Qcul Qcum Qcun Qcuo Qcup QcnU QcnT.
 
Import QlZ Qcuq QdJc QdJg.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>YdF(Ydz arr)item p k \/Q p k in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)YbC=Some(ValWord buf) ->FLOOKUP(globals b)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock mid ->Yj2 b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Yba start ws ->Yby b msg ->Yl b=Yl en ->Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q) ->YlM en dir ->YaC en ws item ->Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yo5 en dir tx ->96<=w2n stop-w2n packet ->YqS tailfin en tx packet ->YEr item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,mid) ->reached YbB b YbJ mid ->let High:=YdF(Ydz arr)item in
Ybc start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgR pl bo a ->YfA owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len/\YPi arr buf tx packet msg c len) ->Yaw Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YV c len p k) ->
(forall c len,Q c len ->Ykc b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yia mid tx h0 outer sources/\
Y7 mid bs tx msg fence first(fun b n=>owns b n \/Ydp sources b n) /\
forall inner,reached YbJ mid Ygm inner ->lower<=clock inner ->
(exists X,YhN inner h0 sources X) /\Ykd mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Yka7 input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Ydp sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ypx tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)YbB b _ _(YP _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(Yeg mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Ykc b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjIT bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydp sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ypx tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(Ycw tailfin h0(Yx r) (Yau r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YM6 mid bs tx msg fence first owns Q Src _ _).
- exact(YixS mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yej mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdK mid dir(Ypp Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(YBt mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YixR b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(Yixr b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaH=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(Yk5 input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YCk pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YCk pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->YfA owns lo bs arr buf a).
{ intros a J;refine(Yixt bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)YbC=Some(ValWord buf)).
{ rewrite(proj2(Yal _ _(proj1 builder_key_checks)YbB b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Yba start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Ya8 mid top' top actual item(YaQ mid top' actual Rd')
(YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(YjJE mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YV in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjIQ;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End QdJh.
Module QdJi.
Import Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz QYo QcnS QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import Qij Qag QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA Qdh Qfd Qhz QkS Qep QwC QrD QFR.
Import QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj.
Import QMJ QUC QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QGx QAx QYc QHg QaR QG Qaz Qvx Qu4 QsT QwU QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QN QT Qaf QJ Qbt QbX QaP QaT QqF Qck QbN Qay Qap Qaa Qac QdR Qda QyY QeT Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QN5 QrD QVJ QW7 Qd8 Qep QcF.
Import QEE QbA QwC Qfd QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QXz Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa Qac Qb32 QiG Qys Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QyY QeT QR5 QNU QcpL Q7k Qd3S Qcar QLZ QZn QMP QJM QaR Qd3T.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import Qu4 QsT QwU QlZ QgV QdJh.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai sys ->reached Yai sys Ybm en ->reached Ybm en YbB b ->Yl b=Yl en ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,z) ->lower<=clock z ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbR sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yas out ->reached Yas out Ybm en ->YjQJ packet sys out en b bs pl rows n bo arr) ->YdW start en bs arr ->reached YbB b YbJ z ->exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources/\
(exists owns,Y7 z bs tx msg fence first owns) /\
forall inner,reached YbJ z Ygm inner ->lower<=clock inner ->
(exists X,YhN inner h0 sources X) /\Ykd z inner tx.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YPN start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(YivY start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbX b hp ws item)by(change(YbX(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaE _ _ _ _ ToEn);pose proof(YaE _ _ _ _ Build);pose proof(YaE _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Yivo start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Yivp ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YUn _ _ _ Code Route key J).
exact(YUn _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(YixE sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Yivq start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)YbC=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)YbC=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YixA sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YV c l p k)by(intros c l[]).
pose proof(YixF sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yak bs tx)by(unfold Yak;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:YqS tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(Yiet tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YV bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YV;lia. }
unfold YV in Gap;lia. }
pose proof(Yeg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Yivx sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite<-Frame;exact Htop. }
destruct(YixB sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(Yf1J sys b(YCa sys en b AcOrigin(YFq en b Frame))Origin Pair0)as Pair.
destruct(YixG sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->YdK b dir(YiP c l))by(intros c l[]).
assert(Limit0:YdK b dir(Ypp Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YBt b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->forall c k,YZ ix c k ->(forall p0 k0,Q p0 k0 ->YV p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yze en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YGN b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ypx b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaC en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Yqc en b w0 i0 Live(f_equal(@Yy _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:YaC b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(Y7C item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(Yixp sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgR pl bo a ->YfA region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfA;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYD sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdJi.
Module QdJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition scan_mark(p:prog 64):bool:=match p with|Dec key _ e _=>if bool_decide(key=strlit "icap")then match e with panLang.Load _(Op _(Var Local o::_)) =>bool_decide(o=strlit "inner")|_=>false end else false|_=>false end.
Example YkaE:forallb(YaG scan_mark Yxl)(functions guestAst)=true/\
excludes_site scan_mark Yxl Ydk=true/\
True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example scan_merge_cut:forallb(cut_entry merge_mark scan_mark Yxl)(functions guestAst)=true/\
Yfc merge_mark scan_mark Yxl Yai=true/\
Yfc merge_mark scan_mark Yxl Ygm=false/\
YeY merge_mark Yai=[Ybm;Ybm;Ybm;Ybm].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_incorporation_split:exists q,Yi guestFn_incorporate_tx_into_block=Seq YbB q/\excludes_site scan_mark Yxl q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example scan_marked:scan_mark Ygm=true.
Proof. reflexivity. Qed.
Example scan_loop_split:exists g1 g2 g3,Yi guestFn_update_builder_from_tx=Dec(strlit "idx")One g1(Dec(strlit "aw")One g2(Dec(strlit "cap")One g3(Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq(While outer_guard Ydk) (Dec(strlit "outer")One Ye8A Ytg))))).
Proof.
do 3 eexists;change(Yi guestFn_update_builder_from_tx)with YnQ;rewrite builder_entry_shape;unfold Y9s;rewrite account_scan_shape;unfold Ye8C;rewrite storage_tail_shape;reflexivity.
Qed.
Example scan_site_marks:merge_mark Ybm=true/\scan_mark Ybm=false/\scan_mark YbB=false.
Proof. repeat split;reflexivity. Qed.
Example scan_loop_scope:excludes_site scan_mark Yxl(While outer_guard Ydk)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma none_code {F}(p:prog 64)(s t:state 64 F):code s=Yh ->evaluate(p,s)=(None,t) ->code t=Yh.
Proof. intros C E;exact(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Opaque Ygm Ytg Ydk excludes_site.
Lemma YkaF {F}(s u:state 64 F)p:code s=Yh ->excludes_site scan_mark Yxl p=true ->reached p s Ygm u ->False.
Proof. intros C E R;pose proof(YaU _ _(proj1 YkaE)p s _ u C E R)as Bad;rewrite scan_marked in Bad;discriminate Bad. Qed.
Local Ltac Yh1 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkaG {F}(sys st:state 64 F):code sys=Yh ->reached Yai sys Ygm st ->exists inc b first z,reached Yai sys Ybm inc/\reached Ybm inc YbB b/\
Yl b=Yl inc/\reached YbB b(While outer_guard Ydk)first/\Yl first=Yl b/\
evaluate(While outer_guard Ydk,first)=(None,z) /\reached YbB b YbJ z/\reached YbJ z Ygm st.
Proof.
intros C R;destruct scan_merge_cut as(Closed&Root&Bad&Only);destruct scan_site_marks as(_&N1&N2).
destruct(Yfo _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc4 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Ybm)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ygm=Ybm)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaF t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YR8 _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ygm=YbB)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yi guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbB b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yh)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaF _ _ _ Cf scan_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdJj.
Module Q3S.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf Qa4 QeD QaN Qdg Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YkaH(v:panSem.v 64):One=shape_of v ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];[eexists;reflexivity|discriminate|discriminate]. Qed.
Lemma YkaI {F}(s t:state 64 F)a b v:evaluate(Yi guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t) ->exists w,v=ValWord w.
Proof.
intro E;change(evaluate(Seq(If Ybkh Ybki Skip)Ybkd,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ybkh)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
change(match(if negb(bool_decide(w=n2w 0))then evaluate(Ybki,s)else evaluate(Skip,s))with(None,u)=>evaluate(Ybkd,u)|r=>r end=(Some(panSem.Return(panSem.RStruct[a;b;v])),t))in E||idtac.
assert(C:evaluate(Ybki,s)=(Some(panSem.Return empty_item),empty_locals s))by(rewrite evaluate_eqn;reflexivity).
assert(K:evaluate(Skip,s)=(None,s))by(rewrite evaluate_eqn;reflexivity).
assert(Q:evaluate(Ybkd,s)=(Some(panSem.Return(panSem.RStruct[a;b;v])),t) \/panSem.RStruct[a;b;v]=empty_item).
{ rewrite ?C,?K in E;destruct(_:bool)in E;[|left;exact E];right;exact(eq_sym(f_equal(fun z=>match fst z with Some(panSem.Return q)=>q|_=>empty_item end)E)). }
destruct Q as[R|Z];[|unfold empty_item in Z;injection Z as _ _ ->;eexists;reflexivity].
destruct(YdHk _ _ _ _ _ _ _ R)as(v1&u1&_&_&R1&_).
destruct(YdHk _ _ _ _ _ _ _ R1)as(v2&u2&_&_&R2&_).
destruct(YdHk _ _ _ _ _ _ _ R2)as(v3&u3&_&_&R3&_).
destruct(YdHk _ _ _ _ _ _ _ R3)as(v4&u4&_&Sh&R4&_).
destruct(YkaH v4 Sh)as(w4& ->).
rewrite evaluate_eqn in R4;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R4.
rewrite !FLOOKUP_UPDATE in R4;cbn in R4;destruct(_<=?_)in R4;[injection R4 as _ _ E4 _|discriminate R4].
exists w4;symmetry;exact E4.
Qed.
 
Lemma YkaJ(initial z st:S)bs tx msg fence first owns h0 outer sources X:mapped initial ->mapped st ->reached QG.entry_call initial YbJ z ->reached YbJ z Ygm st ->Y7 z bs tx msg fence first owns ->Yia z tx h0 outer sources ->YhN st h0 sources X ->Ykd z st tx ->Ye7s st(strlit "inner")inner_limit.
Proof.
intros M Ms Root At Tabs Dir Rows Snap.
destruct(YeOz YbJ initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&a&ptr0&_&_&Item&_&Ptr&_).
destruct(YkaI en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkZe initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(r&I&Ad&Wd).
pose proof(proj1(Rows r I Wd))as Rdy.
refine(YkZS st(strlit "inner")ptr inner_limit _ Ptr);rewrite<-Ad.
refine(YkZT st(Yx r) (YCT(table_stride r))inner_limit(YkZf _ _) (YkZR st h0 r Ms Rdy)).
exact(proj1(proj2(proj2 Rdy))).
Qed.
Theorem YkaK input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yk0a start lower ->forall sys st,reached QG.entry_call start Yai sys ->reached Yai sys Ygm st ->lower+1<=clock st ->Ye7s st(strlit "inner")inner_limit.
Proof.
intros D start U P Scans sys st Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YkaG sys st(YP _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z&Route&Build&Frame&Visit&Entry&Loop&Tail&Scan).
assert(Tz:lower+1<=clock z)by(pose proof(YaE _ _ _ _ Scan);lia).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3;pose proof(YaE _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YDr input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdW start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YPN start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Yj6A start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YjQP out start sys o inc inc bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(builder_directory out input ctxt s0 k sys inc b fh z bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YjQP out start sys o inc b bo arr pl rows n bs cell M(Yae _ _ _ D)Root State Places Init Route Selected(YjQO out sys inc b bs pl rows n bo arr Frame Work)). }
destruct(All st Scan Time)as((X&Rows) &Snap).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Route(Yn _ _ _ _ _ _ Build Tail)))as Rz.
exact(YkaJ start z st bs tx msg fence first owns h0 outer sources X M(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rz Scan))Rz Scan Tabs Dir Rows Snap).
Qed.
End Q3S.
Module QAG.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcB Qa5W Qa5Y QAb Qa3I Qa5Z Qa5X QbM Qa0Y QcT Qau QT QN QQ Qat QfN Qa1Y Qa0X QbR Qnn QJ QdIv.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition decoder_row:N:=688454782106515.
Example YkaL:YdL(YaW capped_prices) (snd YkK)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=8612008928130364014798.
Example capped_decoder_checked:YasX(YaW capped_prices) (YasT(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaW decoder_from_row YasT decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3J F(Yi guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yci F YI(snd YkK)decoder_row)by exact(Ye8 _(capped_prices_sound F)_ _ YkaL).
assert(Node:@Yaf0 F(strlit "_decode_witness_node") (YasT(decoder_from_row decoder_row))).
{ apply(YasW _(Yi guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasU F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yaf8 _ _ _(capped_prices_sound F) (YafG _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yi guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->Yb2 root start(Yi guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
 
Definition YkaM d f:=if bool_decide(f=strlit "decode_witness_to_mpt")then Some d else YaW capped_prices f.
Definition YkaN d:=YdL(YkaM d) (Yi guestFn_mpt_from_witness).
Definition YUT:N:=8612008928130364014904.
Example capped_from_checked:YkaN capped_decoder_price=Some YUT.
Proof. vm_compute;reflexivity. Qed.
Lemma YkaO:FLOOKUP Yh(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yi guestFn_decode_witness_to_mpt,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkaP {F} root(start:state 64 F)d:Yb2 root start(Yi guestFn_decode_witness_to_mpt)d ->YiD root start(YkaM d).
Proof.
intros D f ps p sh m L C;unfold YkaM in C;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst f;rewrite YkaO in L;injection L as _<- _;injection C as<-;exact D.
- apply Ye1;exact(capped_prices_sound F f ps p sh m L C).
Qed.
Theorem YkaQ {F} root(start:state 64 F)d n:YkaN d=Some n ->Yb2 root start(Yi guestFn_decode_witness_to_mpt)d ->Yb2 root start(Yi guestFn_mpt_from_witness)n.
Proof.
intros Q D;exact(YN6 root start _ _(YkaP root start d D)_ _(YTu _)Q).
Qed.
End QAG.
Module QdJk.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qtu FrameIterationWork Qba Qr5 QQ6 QbR QbH Qx8 QbM Qat QcL.
Import QFA QAb QiD QaF8 Qa50.
Import QbR QAG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition YkaR start dec cut:=(Yauy|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",start))
|+ (strlit "decode_witness_to_mpt",dec) |+ (strlit "htab_truncate",cut).
Definition round_table start dec cut:=List.fold_left YPk Ybqe(YkaR start dec cut).
Definition round_quote start dec cut:=YdL(YaW(round_table start dec cut))YU.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yauy Yaa7.
End Round.
 
Lemma YkaS {F}:@Yci F YI(Yi guestFn_fq12_inv)Qa6C.Yazw.
Proof. intros s r t k M E NT W;exact(QaJO.YcAN s t r k M E NT W). Qed.
 
Definition YkaT:=145478059603134880673744968165705871152064546878861753790083257517.
End QdJk.
Module QdJl.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition loc x:exp 64:=Var Local(strlit x).
Definition num n:exp 64:=panLang.Const(n2w n).
Definition YkaU:=Cmp asm.Equal(loc "again") (num 1).
Definition YkaV:=Seq(Assign Local(strlit "qhat") (Op asm.Sub[loc "qhat";num 1]))
(Seq(Assign Local(strlit "rhat") (Op asm.Add[loc "rhat";loc "vtop"])) (Assign Local(strlit "again") (num 1))).
Definition YkaW:=Cmp asm.Lower(Op asm.Or[panLang.Shift ast.Lsl(loc "rhat") (num 32);loc "ujn2"]) (Panop Mul[loc "qhat";loc "vsec"]).
Definition YkaX:=Seq(Assign Local(strlit "again") (num 0)) (If(Cmp asm.Lower(loc "rhat") (num 4294967296)) (If YkaW YkaV panLang.Skip)panLang.Skip).
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Local Transparent Yh.
Local Opaque Yh.
Section Trial.
Variable F:Type.
Definition YkaY:N:=Eval vm_compute in match price(fun _ _=>None) (fun _ _=>None)0 YkaX[]with Some r=>rc r|None=>0 end.
Lemma YkaZ(s:state 64 F)r t k:mapped s ->evaluate(YkaX,s)=(r,t) ->r<>Some TimeOut ->source_work YI YkaX s=Some k ->k<=YkaY/\r<>Some panSem.Continue.
Proof.
intros M E Nt W;destruct(price(fun _ _=>None) (fun _ _=>None)0 YkaX[])as[o|]eqn:Q;[|vm_compute in Q;discriminate Q].
replace YkaY with(rc o)by(vm_compute in Q;injection Q as<-;reflexivity).
assert(H:meets F o r t k)by(refine(price_sound(fun _ _=>None) (fun _ _=>None)0 F _ _ YkaX s[]o M(knows_none F s)Q r t k E Nt W);intros ? ? ? H;discriminate H).
destruct H as[Le H];split;[exact Le|intros ->;exact H].
Qed.
Definition digit(s:state 64 F) (q:word 64):=FLOOKUP(locals s) (strlit "qhat")=Some(ValWord q).
Lemma paid_eq n j k:Yji n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac step_in E:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
Lemma lowered(s t:state 64 F):evaluate(YkaV,s)=(None,t) ->exists q,digit s q/\digit t(q-n2w 1)%w.
Proof.
intro E;unfold YkaV in E;step_in E.
destruct(evaluate(Assign _ _ _,s))as[o u]eqn:A;destruct o;[discriminate E|].
step_in A;cbn[loc num eval extra.OPT_MMAP]in A;unfold digit;destruct(FLOOKUP(locals s) (strlit "qhat"))as[[[q]|?|? ?]|];try discriminate A.
cbn[wordLang.word_op ValWord option_map]in A;exists q;split;[reflexivity|].
pose proof(fun Fr=>Ybi(strlit "qhat")_ Fr u t None E Logic.I)as K;rewrite K by(vm_compute;reflexivity);clear K E.
cbn in A;destruct(is_valid_value _ _ _ _);[|discriminate A];injection A as<-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
Qed.
Lemma kept_zero(s t:state 64 F):FLOOKUP(locals s) (strlit "again")=Some(ValWord(n2w 0)) ->evaluate(If(Cmp asm.Lower(loc "rhat") (num 4294967296)) (If YkaW YkaV panLang.Skip)panLang.Skip,s)=(None,t) ->FLOOKUP(locals t) (strlit "again")=Some(ValWord(n2w 0)) \/exists q,0<w2n q/\digit s q/\digit t(q-n2w 1)%w.
Proof.
intros Z E;step_in E;destruct(eval s _)as[[[c]|?|? ?]|];try discriminate E;destruct(negb _);[|step_in E;injection E as<-;left;exact Z].
step_in E;destruct(eval s YkaW)as[v|]eqn:V;[|discriminate E];destruct v as[[d]|?|? ?];try discriminate E.
destruct(negb _)eqn:D;[|step_in E;injection E as<-;left;exact Z].
destruct(lowered s t E)as(q&Q1&Q2);right;exists q;split;[|split;assumption].
destruct(N.eq_dec(w2n q)0)as[Z0|];[exfalso|lia];apply w2n_eq_0 in Z0;subst q.
unfold YkaW in V;cbn[loc num eval extra.OPT_MMAP]in V;unfold digit in Q1;rewrite Q1 in V.
destruct(FLOOKUP(locals s) (strlit "vsec"))as[[[y]|?|? ?]|];destruct(FLOOKUP(locals s) (strlit "rhat"))as[[[x]|?|? ?]|];try discriminate V;destruct(FLOOKUP(locals s) (strlit "ujn2"))as[[[z]|?|? ?]|];cbn in V;try discriminate V.
all:injection V as<-;apply negb_true_iff in D;revert D;replace(n2w 0*y)%w with(n2w 0:word 64)by(apply word_eq_w2n;unfold word_mul;rewrite w2n_n2w;reflexivity).
all:rewrite Bool.orb_true_r;cbn[negb];rewrite(proj2(bool_decide_spec _)eq_refl);discriminate.
Qed.
Definition Ykaa(s:state 64 F)n:=forall q,digit s q ->w2n q<=n.
Lemma Ykab(s t:state 64 F)n:Ykaa s n ->evaluate(YkaX,s)=(None,t) ->FLOOKUP(locals t) (strlit "again")=Some(ValWord(n2w 0)) \/0<n/\Ykaa t(n-1).
Proof.
intros Low E;unfold YkaX in E;step_in E;destruct(evaluate(Assign _ _ _,s))as[o u]eqn:A;destruct o;[discriminate E|].
step_in A;cbn[num eval]in A;destruct(is_valid_value _ _ _ _);[|discriminate A];injection A as<-.
assert(Za:FLOOKUP(locals(set_kvar Local(strlit "again") (ValWord(n2w 0))s)) (strlit "again")=Some(ValWord(n2w 0))).
{ cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
destruct(kept_zero _ t Za E)as[Z|(q&P&D1&D2)];[left;exact Z|right].
assert(Q:digit s q).
{ unfold digit in D1|-*;cbn[set_kvar set_var set_locals locals]in D1;rewrite FLOOKUP_UPDATE in D1;destruct(decide _)as[B|_];[vm_compute in B;discriminate B|exact D1]. }
pose proof(Low q Q);split;[lia|];intros q' Q';unfold digit in D2,Q';rewrite D2 in Q';injection Q' as<-;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia.
Qed.
Definition Ykac:=YI(While YkaU YkaX)+YkaY.
Lemma Ykad n:forall s:state 64 F,mapped s ->Ykaa s(N.of_nat n) ->forall r t k,evaluate(While YkaU YkaX,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While YkaU YkaX)s=Some k ->k<=Ykac*(N.of_nat n+2).
Proof.
set(c:=YI(While YkaU YkaX)).
assert(Cs:c<=Ykac)by(unfold Ykac;fold c;lia).
assert(Z:forall s:state 64 F,FLOOKUP(locals s) (strlit "again")=Some(ValWord(n2w 0)) ->forall k,source_work YI(While YkaU YkaX)s=Some k ->k<=Ykac).
{ intros s Q k W;rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;fold c in W.
replace(eval s YkaU)with(Some(ValWord(n2w 0:word 64)))in W;[|cbn[YkaU loc num eval];rewrite Q;reflexivity].
cbn[ValWord]in W;rewrite(proj2(bool_decide_spec _)eq_refl)in W;cbn[negb andb]in W;pay W;lia. }
induction n as[|n IH];intros s M Low r t k E Nt W.
all:rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;fold c in W;step_in E.
all:destruct(eval s YkaU)as[[[w]|?|? ?]|];try(injection E as<- <-;pay W;lia).
all:destruct(negb(bool_decide _));cbn[andb]in W;[|pay W;lia];destruct(clock s=?0);[injection E as<- <-;contradiction|];cbn[negb andb]in W.
all:destruct(evaluate(YkaX,dec_clock s))as[o u]eqn:B;rewrite<-Ya7 in W;destruct(YaL YI YkaX(dec_clock s))as[j J];rewrite J in W.
all:assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
all:destruct(YkaZ(dec_clock s)o u j(M:mapped(dec_clock s))B No J)as[Lj Nc];assert(Bd:c+j<=Ykac)by(unfold Ykac;fold c;lia).
all:destruct o as[o|].
1,3:destruct o;cbn[Yk8]in W;try contradiction;try solve[pay W;nia].
all:cbn[Yk8]in W;destruct(YaL YI(While YkaU YkaX)u)as[h Hh];rewrite Hh in W;pay W.
all:destruct(Ykab(dec_clock s)u _ Low B)as[Zu|[P Lu]];[pose proof(Z u Zu h Hh);nia|].
- lia.
- pose proof(IH u(YQ _ _ _ _ B(M:mapped(dec_clock s)))ltac:(intros q Q;pose proof(Lu q Q);lia)r t h E Nt Hh);nia.
Qed.
Definition Ykae:N:=Eval vm_compute in Ykac*(wrap+2).
Theorem Ykaf:@Yci F YI(While YkaU YkaX)Ykae.
Proof.
intros s r t k M E Nt W;change Ykae with(Ykac*(wrap+2)).
rewrite<-(N2Nat.id wrap);refine(Ykad _ s M _ r t k E Nt W);rewrite N2Nat.id;intros q _;pose proof(Ymh q);lia.
Qed.
End Trial.
End QdJl.
Module QnX.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ QdJl.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
 
Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end|Var Local x=>match b with Var Local y=>YgP x y|_=>false end|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with|panLang.Skip=>match b with panLang.Skip=>true|_=>false end|Assign Local x e=>match b with Assign Local y f=>andb(YgP x y) (exp_same e f)|_=>false end|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(Yey x y);[congruence|discriminate H].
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
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:YgP ?x ?y=true|- _=>destruct(Yey x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
 
Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(Yos*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a|Some o=>match YaW(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Yci F YI(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Ydt F(YaW(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Ydt F(YaW m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yh(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydt F(YaW(fst a|+ (strlit f,rc o)))).
{ refine(Ymx(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaW(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkaU,YkaX),Ykae)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(Ykaf F)|constructor]. Qed.
End QnX.
Module QdJm.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Open Scope N_scope.
Import QcB Qa5U QdJl QnX.
Local Opaque evaluate source_work.
 
Definition Ykag:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)];Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,1024);top];Sink 2 "pre_modexp"].
Definition Ykah:N:=936560519605966617513844802922776552058454558.
Definition Ykai:state2:=List.fold_left(take trial_text)Ykag(YK4,[]).
Example modexp_checked:YaW(fst Ykai) (strlit "pre_modexp")=Some Ykah.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh YK4 YaW.
End QdJm.
Module QdJn.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Open Scope N_scope.
Import QcB Qa5U QdJl QnX.
Local Opaque evaluate source_work.
 
Lemma Ydvn:FLOOKUP Yh(strlit "pre_alt_bn128_mul")=Some([],(Yi guestFn_pre_alt_bn128_mul,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh YK4 YaW.
End QdJn.
Module QQI.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qtu FrameIterationWork Qba Qr5 QQ6 QbR QbH Qx8 QbM Qat QcL.
Import QFA QAb QiD QaF8 Qa50.
Import QAG Qgt QjJ Qa5U Qa2j Qqd QbR QdJk QdJm QdJn.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qoe Qwx QbM Q3m QwE Qqd QIp QjZ.
Import Qw9 Qyn QdIs IRBackCapDecoderItems QdIu.
Import Qa2j Q67 QUR QcB QdIv QdJ7 QdIq QdJ3.
Open Scope N_scope.
 
Local Opaque evaluate Yh source_work.
 
Definition Yvk(f:string) (n:N):mlstring*N:=(strlit f,n).
Definition Ykaj(m:Yos) (a:mlstring*N):Yos:=m|+a.
Definition entry_ok(m:Yos) (a:mlstring*N):bool:=match FLOOKUP Yh(fst a)with|Some(args,(p,_))=>match traversal_quote(fst a)args(YaW m)p with Some k=>k<=?snd a|None=>false end|None=>false end.
Fixpoint list_ok(m:Yos) (l:list(mlstring*N)):bool:=match l with[]=>true|a::r=>andb(entry_ok m a) (list_ok(Ykaj m a)r)end.
Definition Ykak:Yos:=Yauy|+ (strlit "trie_lookup",trie_lookup_price) |+ (strlit "u256_div",YkQo) |+ (strlit "u256_divmod",YkQn) |+ (strlit "taylor_exponential",YkTU)
|+ (strlit "memeq",YkPb) |+ (strlit "htab_find_leaf",167189148973) |+ (strlit "htab_set",YkRK) |+ (strlit "rlp_item_header",header_cost) |+ (strlit "rlp_item",item_cost) |+ (strlit "rlp_list_count",count_steps Yje)
|+ (strlit "rlp_item_total_unchecked",slot_cost) |+ (strlit "rlp_list_to_slices",slices_cost).
Definition Ykal:list(mlstring*N):=[Yvk "u256_div" 4380867041933;Yvk "op_div" 8206776867868;Yvk "u256_sdiv" 4380867042205;Yvk "op_sdiv" 8206776868140;Yvk "u256_mod" 4380867041933;Yvk "op_mod" 8206776867868;Yvk "u256_smod" 4380867042202;Yvk "op_smod" 8206776868137;Yvk "u256_addmod" 43556142965880123371144357138776065449586;Yvk "op_addmod" 43556142965880123371144357142601975275556;Yvk "u256_mulmod" 87112285931760246742288714273171263858930;Yvk "op_mulmod" 87112285931760246742288714276997173684900;Yvk "htab_has" 1255862677188;Yvk "is_warm_address" 1255862677196;Yvk "access_gas_cost" 1255862677207;Yvk "warm_address" 51638118288557;Yvk "warm_after_charge" 51638118288566;Yvk "htab_get" 1255862677210;Yvk "record_pre_state_read" 51638118288557;Yvk "ws_account_leaf" 1087449530872217556913658298682;Yvk "_rlp_validate_items_body" 41947896023615520373664;Yvk "rlp_validate_items" 41947896023615520373693;Yvk "rlp_item_total" 41947896023615520374715;Yvk "rlp_decode_fully" 161745781229418;Yvk "decode_account_from_leaf" 1143699139850593075372;Yvk "ws_get_account_optional" 1087449532015916696764251374159;Yvk "get_pre_state_account_optional" 1087449532015916801296350628503;Yvk "get_account_optional" 1087449532015916854190331594287;Yvk "get_account" 1087449532015916854190331594419;Yvk "op_balance" 1087449532015916910910222386404;Yvk "nodedb_lookup" 1255862677235;Yvk "ws_get_code" 2344536205448;Yvk "get_code" 65234873027958;Yvk "ext_code_of" 1087449532015916919425204622387;Yvk "op_extcodesize" 1087449532015916976145095414381;Yvk "op_extcodecopy" 1087449532015916983916474748463;Yvk "op_extcodehash" 1087449533214955280802556342750].
Definition second_prices:list(mlstring*N):=[Yvk "op_selfbalance" 1087449532015916858016241420294;Yvk "calculate_blob_gas_price" 80812733192315593074064617128665;Yvk "op_blobbasefee" 80812733192315593077890526954543;Yvk "is_warm_storage_key" 8907682328489;Yvk "warm_storage_key" 59289937939850;Yvk "stor_lookup" 2511725354439;Yvk "ws_storage_root_of" 1087449532015916696764251374173;Yvk "_decode_step" 688454782106479;Yvk "_resolve_step" 163001643906831;Yvk "jset" 56719890791569;Yvk "set_storage" 1087449532015916968885975855206;Yvk "get_transient_storage" 8907682328525;Yvk "op_tload" 12733592155142;Yvk "htab_del" 1255862677366;Yvk "jdel" 6337635180394;Yvk "set_transient_storage" 70709345623389;Yvk "op_tstore" 70709345624249;Yvk "is_account_alive" 1087449532015916859291544695462;Yvk "ws_account_has_storage" 1087449532015916697852924902368;Yvk "account_has_storage" 1087449532015916752002768545397;Yvk "account_deployable" 2174899064031833607281773668033;Yvk "set_account" 56719890791579;Yvk "destroy_storage" 1093706311323789467832126087725211;Yvk "destroy_account" 1093706311323789467888845978516799;Yvk "modify_state_commit" 1093706311323789467950667082409548;Yvk "increment_nonce" 1094793760855805384808683323829720;Yvk "mark_account_created" 51638118288557;Yvk "move_ether" 2189587521711610769617366647659649;Yvk "fn_mul" 87112285931760246742288714273171263858938;Yvk "calculate_delegation_cost" 1087449532015916924506977125385;Yvk "op_selfdestruct" 2192849870307658520312400049863594;Yvk "set_code" 1095881210386677601610516352190547;Yvk "create_finish" 1095881210386677601614342262016481;Yvk "htab_union_into" 952555152518169138808732485776159;Yvk "incorporate_child_on_success" 1023130731924013792716757759062699;Yvk "frame_epilogue" 675953420154443502297263307571].
Definition Yhmc:=List.fold_left Ykaj Ykal Ykak.
Definition Ykam:=List.fold_left Ykaj second_prices Yhmc.
Example Ykan:list_ok Ykak Ykal=true.
Proof. vm_compute;reflexivity. Qed.
Example second_checked:list_ok Yhmc second_prices=true.
Proof. vm_compute;reflexivity. Qed.
Example seed_shapes:FLOOKUP Yh(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yi guestFn_trie_lookup,Comb[One;One;One])) /\
FLOOKUP Yh(strlit "u256_div")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yi guestFn_u256_div,Comb[One;One;One;One])) /\
option_map(fun a=>fst(snd a)) (FLOOKUP Yh(strlit "u256_divmod"))=Some(Yi guestFn_u256_divmod) /\
option_map(fun a=>fst(snd a)) (FLOOKUP Yh(strlit "taylor_exponential"))=Some(Yi guestFn_taylor_exponential).
Proof. repeat split;vm_compute;reflexivity. Qed.
Section Sound.
Variable F:Type.
Local Opaque YaW traversal_quote Yauy Ykak Ykal second_prices.
Lemma Ykao l m:list_ok m l=true ->@Ydt F(YaW m) ->@Ydt F(YaW(List.fold_left Ykaj l m)).
Proof.
revert m;induction l as[|[f n]r IH];intros m Q E;[exact E|];cbn[list_ok List.fold_left]in Q|-*;apply andb_true_iff in Q as[Q R];apply(IH _ R).
unfold entry_ok in Q;cbn[fst snd]in Q;destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(traversal_quote f ps _ p)as[k|]eqn:T;[|discriminate Q];apply N.leb_le in Q.
refine(Ymx m f ps p sh n E D _);intros s x t j M V Nt W.
exact(N.le_trans _ _ _(YaKI _ _ _ _ _ _ E D T s x t j M V Nt W)Q).
Qed.
Local Transparent Ykak.
Lemma Ykap m f p n:@Ydt F(YaW m) ->option_map(fun a=>fst(snd a)) (FLOOKUP Yh f)=Some p ->@Yci F YI p n ->@Ydt F(YaW(m|+ (f,n))).
Proof. intros E D P;destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:Q;[|discriminate D];cbn[option_map fst snd]in D;injection D as ->;exact(Ymx m f ps p sh n E Q P). Qed.
Lemma Ykaq:@Ydt F(YaW Ykak).
Proof.
destruct seed_shapes as(D1&D2&D3&D4);unfold Ykak.
refine(Ymx _ _ _ _ _ _ _ slices_lookup(slices_price F)).
refine(Ymx _ _ _ _ _ _ _ slot_lookup(YkRe F)).
refine(Ymx _ _ _ _ _ _ _ count_lookup(count_price F)).
refine(Ymx _ _ _ _ _ _ _ item_lookup(item_price F)).
refine(Ymx _ _ _ _ _ _ _ header_lookup(header_price F)).
refine(Ymx _ _ _ _ _ _ _ YkRi YkRM).
refine(Ymx _ _ _ _ _ _ _ leaf_lookup(YkRh F)).
refine(Ymx _ _ _ _ _ _ _ YkPa Ya57).
refine(Ykap _ _ _ _ _ D4(YkTV F)).
refine(Ykap _ _ _ _ _ D3(word_work F)).
refine(Ymx _ _ _ _ _ _ _ D2(YkQp F)).
refine(Ymx _ _ _ _ _ _ _ D1(trie_lookup_work F)).
exact Yauz.
Qed.
Theorem Ykar:@Ydt F(YaW Ykam).
Proof. exact(Ykao _ _ second_checked(Ykao _ _ Ykan Ykaq)). Qed.
End Sound.
End QQI.
Module QGI.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qtu FrameIterationWork Qba Qr5 QQ6 QbR QbH Qx8 QbM Qat QcL.
Import QFA QAb QiD QaF8 Qa50.
Import QAG Qgt QjJ Qa5U Qa2j Qqd QbR QdJk QQI.
Open Scope N_scope.
 
Definition Ykas:list mlstring:=List.map strlit["trie_lookup";"htab_set";"htab_find_leaf";"rlp_item_header";"rlp_item";"rlp_list_count";"rlp_item_total_unchecked";"rlp_list_to_slices";"memeq";"u256_div";"u256_divmod";"taylor_exponential";"op_div";"u256_sdiv";"op_sdiv";"u256_mod";"op_mod";"u256_smod";"op_smod";"u256_addmod";"op_addmod";"u256_mulmod";"op_mulmod";"htab_has";"is_warm_address";"access_gas_cost";"warm_address";"warm_after_charge";"htab_get";"record_pre_state_read";"ws_account_leaf";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_decode_fully";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"nodedb_lookup";"ws_get_code";"get_code";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_selfbalance";"calculate_blob_gas_price";"op_blobbasefee";"is_warm_storage_key";"warm_storage_key";"stor_lookup";"ws_storage_root_of";"_decode_step";"_resolve_step";"jset";"set_storage";"get_transient_storage";"op_tload";"htab_del";"jdel";"set_transient_storage";"op_tstore";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"set_account";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"mark_account_created";"move_ether";"fn_mul";"calculate_delegation_cost";"op_selfdestruct";"set_code";"create_finish";"htab_union_into";"incorporate_child_on_success";"frame_epilogue"].
Definition Ykat(m:Yos) (f:mlstring):Yos:=match YaW Ykam f with Some n=>m|+ (f,n)|None=>m end.
Definition Ykau:Yos:=List.fold_left Ykat Ykas YK4.
Definition Ykav(L:list(mlstring*N)):Yos:=List.fold_right(fun a m=>m|+a)Ykau L.
Definition YN2 {F} (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yh(fst a)=Some(ps,(p,sh)) ->@Yci F YI p(snd a).
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Section Start.
Context {F:Type}.
Local Opaque YK4 YaW Ykam Ykas.
Lemma YIV m f n:@Ydt F(YaW m) ->@YN2 F(f,n) ->@Ydt F(YaW(m|+ (f,n))).
Proof. intros E P;exact(IRBackCapDecoderItems.set_price F m f n E P). Qed.
Lemma Ykaw:@Ydt F(YaW Ykau).
Proof.
unfold Ykau;generalize Ykas as l;assert(E:@Ydt F(YaW YK4))by exact YarS.
revert E;generalize YK4 as m;intros m E l;revert m E;induction l as[|f r IH];intros m E;[exact E|apply IH].
unfold Ykat;destruct(YaW Ykam f)as[n|]eqn:Q;[|exact E].
refine(YIV _ _ _ E _);intros ps p sh D;exact(Ykar F _ _ _ _ _ D Q).
Qed.
Local Opaque Ykau.
Lemma Ykax L:List.Forall(@YN2 F)L ->@Ydt F(YaW(Ykav L)).
Proof. induction 1 as[|[f n]r P _ IH];[exact Ykaw|exact(YIV _ _ _ IH P)]. Qed.
Lemma run_decl:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yi guestFn_run_precompile,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcLP:FLOOKUP Yh(strlit "frame_prologue")=Some([],(Yi guestFn_frame_prologue,One)).
Proof. vm_compute;reflexivity. Qed.
End Start.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Ykam Yaa7.
End Round.
End QGI.
Module QK1.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qqd Qa5U QdJk QhI Qoe Qgt QjJ QUZ.
Open Scope N_scope.
 
 
Definition Ykay:=Yul(YaPg FEMPTY) (strlit "trap_with") |+ (strlit "fq12_inv",Qa6C.Yazw).
Lemma Ykaz {F}:@Ydt F(YaW Ykay).
Proof.
assert(D:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
refine(Ymx _ _ _ _ _ _ _ D YkaS);apply YJn,YaPh.
intros f args p sh n L Q;apply(YaK1 _ _ _ _ _ L);unfold YaW in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
 
Definition Ykb0 m(T:list row) (a:nat*(mlstring*list rng)):=YkXe m(fst a)T(snd a).
Definition Ykb1:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "trap_with",[top]));
(400%nat,(strlit "udivmod",[top;top]));
(400%nat,(strlit "charge_gas",[top]));
(400%nat,(strlit "alloc",[top]));
(400%nat,(strlit "bn254_init",[]));
(400%nat,(strlit "heap_mark",[]));
(400%nat,(strlit "bswap64",[top]));
(400%nat,(strlit "u256_lt",[top;top]));
(400%nat,(strlit "u256_is_zero",[top]));
(400%nat,(strlit "u256_sub",[top;top]));
(400%nat,(strlit "fq_mul",[top;top]));
(400%nat,(strlit "fq_to_mont",[top]));
(400%nat,(strlit "u256_add",[top;top]));
(400%nat,(strlit "fq_add",[top;top]));
(400%nat,(strlit "u256_eq",[top;top]));
(400%nat,(strlit "heap_release",[top]));
(400%nat,(strlit "fq_sub",[top;top]));
(400%nat,(strlit "fq2_mul",[top;top;top]));
(400%nat,(strlit "u256_limb",[top;top]));
(400%nat,(strlit "fq_neg",[top]));
(400%nat,(strlit "fq_inv",[top]));
(400%nat,(strlit "fq_from_mont",[top]));
(400%nat,(strlit "st_be32",[top;top]));
(400%nat,(strlit "st_be64",[top;top]));
(400%nat,(strlit "u256_to_be32",[top;top]));
(400%nat,(strlit "memcpy",[top;top;(32,32)]));
(400%nat,(strlit "memcpy",[top;top;(48,48)]));
(400%nat,(strlit "memcpy",[top;top;(64,64)]));
(400%nat,(strlit "memcpy",[top;top;(96,96)]));
(400%nat,(strlit "memcpy",[top;top;(128,128)]));
(400%nat,(strlit "memcpy",[top;top;(144,144)]));
(400%nat,(strlit "memcpy",[top;top;(192,192)]));
(400%nat,(strlit "memcpy",[top;top;(288,288)]));
(400%nat,(strlit "memcpy",[top;top;(384,384)]));
(1200%nat,(strlit "memcpy",[top;top;(576,576)]));
(1200%nat,(strlit "memcpy",[top;top;(1152,1152)]));
(400%nat,(strlit "memzero",[top;(16,16)]));
(400%nat,(strlit "memzero",[top;(32,32)]));
(400%nat,(strlit "memzero",[top;(64,64)]));
(400%nat,(strlit "memzero",[top;(96,96)]));
(400%nat,(strlit "memzero",[top;(128,128)]));
(400%nat,(strlit "memzero",[top;(192,192)]));
(400%nat,(strlit "memzero",[top;(288,288)]));
(400%nat,(strlit "memzero",[top;(384,384)]));
(1200%nat,(strlit "memzero",[top;(416,416)]));
(1200%nat,(strlit "memzero",[top;(576,576)]));
(1200%nat,(strlit "memzero",[top;(1152,1152)]));
(400%nat,(strlit "is_zero_bytes",[top;(16,16)]));
(400%nat,(strlit "is_zero_bytes",[top;(32,32)]));
(400%nat,(strlit "is_zero_bytes",[top;(47,47)]));
(400%nat,(strlit "is_zero_bytes",[top;(64,64)]));
(400%nat,(strlit "is_zero_bytes",[top;(96,96)]));
(400%nat,(strlit "is_zero_bytes",[top;(128,128)]));
(400%nat,(strlit "is_zero_bytes",[top;(384,384)]));
(400%nat,(strlit "memeq",[top;top;(32,32)]));
(400%nat,(strlit "memeq",[top;top;(64,64)]));
(400%nat,(strlit "memeq",[top;top;(96,96)]));
(400%nat,(strlit "memeq",[top;top;(384,384)]));
(1200%nat,(strlit "memeq",[top;top;(576,576)]));
(400%nat,(strlit "u256_from_be",[top;(32,32)]));
(400%nat,(strlit "bit_length64",[top]));
(400%nat,(strlit "u256_bit_length",[top]));
(400%nat,(strlit "u256_bit",[top;top]));
(400%nat,(strlit "memcpy",[top;top;(0,128)]));
(400%nat,(strlit "memzero",[top;(0,128)]));
(400%nat,(strlit "memcpy",[top;top;(0,96)]));
(400%nat,(strlit "memzero",[top;(0,96)]));
(400%nat,(strlit "memzero",[top;(12,12)]));
(400%nat,(strlit "buffer_read",[top;top;(0,0);(128,128);top]));
(400%nat,(strlit "buffer_read",[top;top;(0,0);(96,96);top]));
(400%nat,(strlit "max",[(0,256);(0,256)]));
(400%nat,(strlit "fq_mul_small",[top;top]));
(400%nat,(strlit "fq_mul_small",[top;(0,82)]));
(400%nat,(strlit "fq12_reduce",[top]));
(400%nat,(strlit "fq12_mul",[top;top;top]));
(400%nat,(strlit "fq12_sqr",[top;top]));
(400%nat,(strlit "fe_mul",[(1,1);top;top;top]));
(400%nat,(strlit "fe_sqr",[(1,1);top;top]));
(400%nat,(strlit "fe_add",[(1,1);top;top;top]));
(400%nat,(strlit "fe_sub",[(1,1);top;top;top]));
(400%nat,(strlit "fe_neg",[(1,1);top;top]));
(400%nat,(strlit "fe_mul_small",[(1,1);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(1,1);top]));
(400%nat,(strlit "fe_eq",[(1,1);top;top]));
(400%nat,(strlit "fe_set_zero",[(1,1);top]));
(400%nat,(strlit "fe_set_one",[(1,1);top]));
(400%nat,(strlit "ecp_set_inf",[(1,1);top]));
(400%nat,(strlit "ecp_is_inf",[(1,1);top]));
(400%nat,(strlit "ecp_double",[(1,1);top;top]));
(400%nat,(strlit "ecp_add",[(1,1);top;top;top]));
(400%nat,(strlit "ecp_mul",[(1,1);top;top;top]));
(400%nat,(strlit "fe_mul",[(2,2);top;top;top]));
(400%nat,(strlit "fe_sqr",[(2,2);top;top]));
(400%nat,(strlit "fe_add",[(2,2);top;top;top]));
(400%nat,(strlit "fe_sub",[(2,2);top;top;top]));
(400%nat,(strlit "fe_neg",[(2,2);top;top]));
(400%nat,(strlit "fe_mul_small",[(2,2);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(2,2);top]));
(400%nat,(strlit "fe_eq",[(2,2);top;top]));
(400%nat,(strlit "fe_set_zero",[(2,2);top]));
(400%nat,(strlit "fe_set_one",[(2,2);top]));
(400%nat,(strlit "ecp_set_inf",[(2,2);top]));
(400%nat,(strlit "ecp_is_inf",[(2,2);top]));
(400%nat,(strlit "ecp_double",[(2,2);top;top]));
(400%nat,(strlit "ecp_add",[(2,2);top;top;top]));
(400%nat,(strlit "ecp_mul",[(2,2);top;top;top]));
(400%nat,(strlit "fe_mul",[(12,12);top;top;top]));
(400%nat,(strlit "fe_sqr",[(12,12);top;top]));
(400%nat,(strlit "fe_add",[(12,12);top;top;top]));
(400%nat,(strlit "fe_sub",[(12,12);top;top;top]));
(400%nat,(strlit "fe_neg",[(12,12);top;top]));
(400%nat,(strlit "fe_mul_small",[(12,12);top;top;top]));
(400%nat,(strlit "fe_is_zero",[(12,12);top]));
(400%nat,(strlit "fe_eq",[(12,12);top;top]));
(400%nat,(strlit "fe_set_zero",[(12,12);top]));
(400%nat,(strlit "fe_set_one",[(12,12);top]));
(400%nat,(strlit "ecp_set_inf",[(12,12);top]));
(400%nat,(strlit "ecp_is_inf",[(12,12);top]));
(400%nat,(strlit "ecp_double",[(12,12);top;top]));
(400%nat,(strlit "ecp_add",[(12,12);top;top;top]));
(400%nat,(strlit "ecp_linefunc",[(12,12);top;top;top;top;top]));
(400%nat,(strlit "bn254_parse_g1",[top;top]));
(400%nat,(strlit "bn254_parse_g2",[top;top]));
(400%nat,(strlit "bn254_g1_to_bytes",[top;top]));
(400%nat,(strlit "bn254_g1_add",[top;top]));
(400%nat,(strlit "bn254_g1_mul",[top;top]));
(400%nat,(strlit "fq12_twist",[top;top]));
(400%nat,(strlit "fq12_cast",[top;top]));
(400%nat,(strlit "fq12_frob",[top;top]));
(400%nat,(strlit "bn254_miller_raw",[top;top;top;top]));
(3000%nat,(strlit "fq12_pow_words",[top;top;top;(44,44)]));
(1%nat,(strlit "bn254_pairing_check",[top;top]))].
Definition Ykb2:list row:=Eval vm_compute in List.fold_left(Ykb0 Ykay)Ykb1([]:list row).
 
Definition Ykb3(a b:rng):=andb(fst a=?fst b) (snd a=?snd b).
Fixpoint list_eqb {A} (e:A ->A ->bool) (l m:list A):bool:=match l,m with[],[]=>true|a::r,b::q=>if e a b then list_eqb e r q else false|_,_=>false end.
Definition Ykb4(a b:row):=if YgP(fst a) (fst b)then if list_eqb Ykb3(fst(snd a)) (fst(snd b))then if fst(snd(snd a))=?fst(snd(snd b))then Ykb3(snd(snd(snd a))) (snd(snd(snd b)))else false else false else false.
Lemma Ykb5 a b:Ykb3 a b=true ->a=b.
Proof. destruct a,b;unfold Ykb3;cbn[fst snd];intro H;apply andb_true_iff in H as[H0 H1];apply N.eqb_eq in H0,H1;congruence. Qed.
Lemma Ykb6 {A} (e:A ->A ->bool):(forall a b,e a b=true ->a=b) ->forall l m,list_eqb e l m=true ->l=m.
Proof.
intros E;induction l as[|a l IH];intros[|b m]H;cbn[list_eqb]in H;try discriminate H;[reflexivity|].
destruct(e a b)eqn:Q;[|discriminate H];rewrite(E a b Q),(IH m H);reflexivity.
Qed.
Lemma row_same a b:Ykb4 a b=true ->a=b.
Proof.
destruct a as[f[args[n r]]],b as[f' [args' [n' r']]];unfold Ykb4;cbn[fst snd];intro H.
destruct(Yey f f');[|discriminate H];destruct(list_eqb Ykb3 args args')eqn:Q;[|discriminate H];destruct(N.eqb_spec n n');[|discriminate H].
apply Ykb5 in H;apply(Ykb6 _ Ykb5)in Q;congruence.
Qed.
Lemma Ykb7:list_eqb Ykb4(List.fold_left(Ykb0 Ykay)Ykb1[])Ykb2=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ykb8:List.fold_left(Ykb0 Ykay)Ykb1[]=Ykb2.
Proof. exact(Ykb6 _ row_same _ _ Ykb7). Qed.
Lemma Ykb9 {F} m T a:@Ydt F(YaW m) ->List.Forall(row_fine F)T ->List.Forall(row_fine F) (Ykb0 m T a).
Proof. intros Env All;destruct a as[n a];unfold Ykb0;cbn[fst snd];exact(YkXg F m n T a Env All). Qed.
Lemma fold_keeps {A B} (f:A ->B ->A) (P:A ->Prop):(forall T a,P T ->P(f T a)) ->forall l T,P T ->P(List.fold_left f l T).
Proof. intros Step;induction l as[|a l IH];intros T H;[exact H|exact(IH _(Step T a H))]. Qed.
Lemma YkbA {F} m l:@Ydt F(YaW m) ->forall T,List.Forall(row_fine F)T ->List.Forall(row_fine F) (List.fold_left(Ykb0 m)l T).
Proof. intros Env;exact(fold_keeps(Ykb0 m) (List.Forall(row_fine F)) (fun T a=>@Ykb9 F m T a Env)l). Qed.
Theorem YkbB {F}:List.Forall(row_fine F)Ykb2.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkbA Ykay Ykb1 Ykaz[] (List.Forall_nil _))_ Ykb8). Qed.
Section Bodies.
Variable F:Type.
 
Lemma YkbC T p n:List.Forall(row_fine F)T ->match record_body Ykay T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yci F YI p n.
Proof.
intros All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ Ykaz All) (YkXf F _ _ 400 Ykaz All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End Bodies.
End QK1.
Module QW0.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition YkbD(e:exp 64):option mlstring:=match e with Var Local x=>Some x|RField _(Var Local x)=>Some x|_=>None end.
Definition YkbE(i:mlstring) (e:exp 64):option N:=match e with|Var Local x=>if YgP i x then Some 1 else None|Panop Mul[Var Local x;panLang.Const w]=>if YgP i x then Some(w2n w)else None|_=>None end.
 
Definition YkbF i(e:exp 64):option(mlstring*exp 64*N):=match e with|Op asm.Add[b;t]=>match YkbD b,YkbE i t with Some x,Some w=>Some(x,b,w)|_,_=>None end|_=>None end.
Fixpoint loads i(e:exp 64):option(mlstring*exp 64*N):=match e with|panLang.Load One a|LoadByte a=>match YkbF i a with Some r=>Some r|None=>loads i a end|RField _ a|panLang.Load _ a=>loads i a|Op _[a]=>loads i a|Op _[a;b]|Panop _[a;b]|Cmp _ a b|panLang.Shift _ a b=>match loads i a with Some r=>Some r|None=>loads i b end|_=>None end.
Fixpoint YkbG i(l:list(exp 64)):option(mlstring*exp 64*N):=match l with[]=>None|e::r=>match loads i e with Some x=>Some x|None=>YkbG i r end end.
Definition clear i x(r:option(mlstring*exp 64*N)):option(mlstring*exp 64*N):=if YgP x i then None else match r with Some(y,b,w)=>if YgP x y then None else r|None=>None end.
Fixpoint must i(p:prog 64):option(mlstring*exp 64*N):=match p with|Dec x _ e q=>match loads i e with Some r=>Some r|None=>clear i x(must i q)end|Assign _ _ e=>loads i e|panLang.Store d e|StoreByte d e=>YkbG i[d;e]
|Seq a b=>match must i a with Some r=>Some r|None=>if framed i a then match must i b with Some(y,c,w)=>if framed y a then Some(y,c,w)else None|None=>None end else None end|If e _ _=>loads i e|panLang.Call _ _ args|DecCall _ _ _ args _=>YkbG i args|_=>None end.
Section Reads.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition YkbH s(b:exp 64) (j:word 64) (w:N):Prop:=exists c,eval s b=Some(ValWord c) /\YkXC(c+j*n2w w)%w.
Lemma YkbI a b:YgP a b=true ->a=b.
Proof. destruct(Yey a b);[auto|discriminate]. Qed.
Lemma YkbJ w:ordinaryDomain w ->YkXC w.
Proof. intro D;destruct(YCp _ D)as[L H];change(2701131776<=w2n w)in L;change(w2n w+8<=33806089704)in H;split;lia. Qed.
Lemma YkbK s i j e x b w a:YkbF i e=Some(x,b,w) ->Ya s i j ->eval s e=Some(ValWord a) ->YkXC a ->YkbD b=Some x/\YkbH s b j w.
Proof.
intros Q I E N;unfold YkbF in Q.
destruct e as[ | | | | | | | | |f es| | | | | |];try discriminate Q;destruct f;try discriminate Q.
destruct es as[|b0[|t[|? ?]]];try discriminate Q.
destruct(YkbD b0)as[x0|]eqn:Bn;[|discriminate Q];destruct(YkbE i t)as[w0|]eqn:St;[|discriminate Q];injection Q as<- <- <-;split;[exact Bn|].
cbn[eval extra.OPT_MMAP]in E;destruct(eval s b0)as[vb|]eqn:Eb;[|discriminate E].
assert(T:eval s t=Some(ValWord(j*n2w w0)%w)).
{ unfold Ya in I;destruct t as[ |k y| | | | | | | | |g gs| | | | |];try discriminate St.
- destruct k;[|discriminate St];cbn[YkbE]in St;destruct(YgP i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkbI in Nm;subst y.
cbn[eval];rewrite I;do 3 f_equal;rewrite<-(n2w_w2n j)at 2;rewrite word_mul_n2w,N.mul_1_r;symmetry;apply n2w_w2n.
- cbn[YkbE]in St;destruct g;destruct gs as[|q0[|q1[|? ?]]];try discriminate St;
(destruct q0 as[ |[]y| | | | | | | | | | | | | |];try discriminate St);try(destruct q1 as[m| | | | | | | | | | | | | | |];discriminate St).
destruct q1 as[m| | | | | | | | | | | | | | |];try discriminate St.
destruct(YgP i y)eqn:Nm;[|discriminate St];injection St as<-;apply YkbI in Nm;subst y;cbn[eval extra.OPT_MMAP];rewrite I;cbn;rewrite n2w_w2n;reflexivity. }
rewrite T in E;destruct vb as[[c]|?|? ?];cbn in E;try discriminate E;exists c;split;[exact Eb|].
injection E as E;rewrite(proj1 WORD_ADD_0)in E;rewrite E;exact N.
Qed.
Lemma YkbL i j:forall e s x b w v,mapped s ->Ya s i j ->loads i e=Some(x,b,w) ->eval s e=Some v ->YkbD b=Some x/\YkbH s b j w.
Proof.
fix IH 1;intros e s x b w v M I Q E;pose proof(proj2 M)as D.
destruct e as[c|k y|es|n e|nm fs|nm e|sh e|e|e|f es|f es|c a1 a2|h a1 a2| | |];cbn[loads]in Q;try discriminate Q.
- cbn[eval]in E;destruct(eval s e)as[v0|]eqn:V;[|discriminate E];exact(IH e s x b w v0 M I Q V).
- cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct sh;try exact(IH e s x b w _ M I Q V);destruct(YkbF i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkbK s i j e x b w a A I V _);rewrite D in E;unfold mem_load in E;cbn[mem_load_f]in E;apply YkbJ.
destruct(classical_dec _)as[Y|]in E;[exact Y|discriminate E].
- cbn[eval]in E;destruct(eval s e)as[[[a]|?|? ?]|]eqn:V;try discriminate E.
destruct(YkbF i e)as[r|]eqn:A;[injection Q as ->|exact(IH e s x b w _ M I Q V)].
refine(YkbK s i j e x b w a A I V _);destruct(mem_load_byte _ _ _ _)as[z|]eqn:L in E;[|discriminate E];exact(YkXD _(byte_read _ _ _ _ _ D L)).
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
+exact(IH a1 s x b w v1 M I Q V1).
+destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- destruct es as[|a1[|a2[|? ?]]];try discriminate Q;cbn[eval extra.OPT_MMAP]in E;destruct(eval s a1)as[v1|]eqn:V1;try discriminate E.
destruct(eval s a2)as[v2|]eqn:V2;[|discriminate E];destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
- cbn[eval]in E;destruct(eval s a1)as[v1|]eqn:V1;[|discriminate E];destruct(eval s a2)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
destruct(loads i a1)as[r|]eqn:L1;[injection Q as ->;exact(IH a1 s x b w v1 M I L1 V1)|exact(IH a2 s x b w v2 M I Q V2)].
Qed.
Lemma YkbM i j s x b w l:forall vs,mapped s ->Ya s i j ->YkbG i l=Some(x,b,w) ->extra.OPT_MMAP(eval s)l=Some vs ->YkbD b=Some x/\YkbH s b j w.
Proof.
induction l as[|e r IH];intros vs M I Q E;[discriminate Q|];cbn[YkbG extra.OPT_MMAP]in Q,E.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[ws|];[|discriminate E].
destruct(loads i e)as[q|]eqn:L;[injection Q as ->;exact(YkbL i j e s x b w v M I L V)|exact(IH ws M I Q eq_refl)].
Qed.
Lemma YkbN s t b x:YkbD b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->eval s b=eval t b.
Proof.
intros Q E;destruct b as[ |k y| |n e| | | | | | | | | | | |];try discriminate Q;[destruct k;[|discriminate Q];injection Q as ->;exact E|].
destruct e as[ |k y| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q];injection Q as ->;cbn[eval];rewrite E;reflexivity.
Qed.
Lemma YkbO s t b x j w:YkbD b=Some x ->FLOOKUP(locals s)x=FLOOKUP(locals t)x ->YkbH s b j w ->YkbH t b j w.
Proof. intros Q E(c&V&N);exists c;split;[rewrite<-(YkbN s t b x Q E);exact V|exact N]. Qed.
Lemma YkbP i j:forall p s u x b w,mapped s ->Ya s i j ->must i p=Some(x,b,w) ->evaluate(p,s)=(None,u) ->YkbD b=Some x/\YkbH s b j w.
Proof.
induction p as[|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |kind f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s u x b w M I Q E;cbn[must]in Q;try discriminate Q;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(loads i e)as[r|]eqn:L;[injection Q as ->;exact(YkbL i j e s x b w v M I L V)|].
destruct(bool_decide _)in E;[|discriminate E];destruct(evaluate(p,_))as[r1 u1]eqn:P;injection E as ->_.
unfold clear in Q;destruct(Yey y i)as[->|Di];[discriminate Q|];destruct(must i p)as[[[y0 c]w']|]eqn:Mp;[|discriminate Q].
destruct(Yey y y0)as[->|Dy];[discriminate Q|];injection Q as -> -> ->.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in P.
assert(Oth:forall z,y<>z ->FLOOKUP(locals(set_var y v s))z=FLOOKUP(locals s)z).
{ intros z Dz;change(FLOOKUP(locals s|+ (y,v))z=FLOOKUP(locals s)z);rewrite FLOOKUP_UPDATE;destruct(decide(y=z));congruence. }
assert(I1:Ya(set_var y v s)i j)by(unfold Ya;rewrite(Oth i Di);exact I).
destruct(IHp(set_var y v s)u1 x b w(M:mapped(set_var y v s))I1 eq_refl P)as[Bn N];split;[exact Bn|].
exact(YkbO _ s b x j w Bn(Oth x Dy)N).
- destruct(eval s e)as[w0|]eqn:V;[|discriminate E];exact(YkbL i j e s x b w w0 M I Q V).
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkbM i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(eval s d)as[v1|]eqn:V1;[|discriminate E];destruct(eval s e)as[v2|]eqn:V2;[|destruct v1 as[[?]|?|? ?];discriminate E].
refine(YkbM i j s x b w[d;e] [v1;v2]M I Q _);cbn[extra.OPT_MMAP];rewrite V1,V2;reflexivity.
- destruct(evaluate(p1,s))as[[z|]u1]eqn:P1;[discriminate E|].
destruct(must i p1)as[r|]eqn:M1;[injection Q as ->;exact(IHp1 s u1 x b w M I eq_refl P1)|].
destruct(framed i p1)eqn:Fi;[|discriminate Q];destruct(must i p2)as[[[y c]w']|]eqn:M2;[|discriminate Q];destruct(framed y p1)eqn:Fy;[|discriminate Q];injection Q as -> -> ->.
assert(Si:FLOOKUP(locals u1)i=FLOOKUP(locals s)i)by exact(Ybi _ _ Fi s u1 None P1 ltac:(cbn;auto)).
assert(Sx:FLOOKUP(locals u1)x=FLOOKUP(locals s)x)by exact(Ybi _ _ Fy s u1 None P1 ltac:(cbn;auto)).
destruct(IHp2 u1 u x b w(YQ _ _ _ _ P1 M)ltac:(unfold Ya;rewrite Si;exact I)eq_refl E)as[Bn N];split;[exact Bn|exact(YkbO u1 s b x j w Bn Sx N)].
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];exact(YkbL i j e s x b w v M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkbM i j s x b w args vs M I Q V).
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:V;[|discriminate E];exact(YkbM i j s x b w args vs M I Q V).
Qed.
Variable c:cmp.
Variable e:exp 64.
Variable i x:mlstring.
Variable b:exp 64.
Variable w:N.
Variable body:prog 64.
Let g:exp 64:=Cmp c(Var Local i)e.
Hypothesis Must:must i body=Some(x,b,w).
Hypothesis Fixed:framed x body=true.
Hypothesis Step:framed_stride i body=Some 1.
Hypothesis Pos:0<w.
Hypothesis Small:w<=2^62.
Variable price:N.
Hypothesis Pay:@Yci F YI body price.
Theorem read_loop:YHM w<dimword 64 ->@Yci F YI(While g body) (YI(While g body)+(YI(While g body)+price)*(YHM w+1)).
Proof.
intros Cap s r t n M E Nt W.
assert(Q:(exists j,Ya s i j) \/eval s g=None).
{ unfold Ya,g;cbn[eval];destruct(FLOOKUP(locals s)i)as[[[j]|?|? ?]|];[left;exists j;reflexivity| | |];right;reflexivity. }
destruct Q as[(j0&I0)|Q].
2:{ rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite Q in W;injection W as<-;lia. }
set(near:=fun j:N=>YkbD b=Some x/\YkbH s b(j0+n2w j)%w w).
assert(Enough:forall m,(forall j,j<=m ->near j) ->m<YHM w).
{ intros m All;destruct(All 0 ltac:(lia))as(_&a&A&_).
refine(record_room(a+j0*n2w w)%w w m Pos Small _);intros j J;destruct(All j J)as(_&a' &A' &N);rewrite A in A';injection A' as<-.
replace(a+j0*n2w w+n2w(j*w))%w with(a+(j0+n2w j)*n2w w)%w;[exact N|exact(YkXV a j0 j w)]. }
set(inv:=fun(st:state 64 F) (m:N)=>exists v,Ya st i(j0+n2w v)%w/\v<=YHM w/\(forall j,j<v ->near j) /\mapped st/\FLOOKUP(locals st)x=FLOOKUP(locals s)x/\m=YHM w+1-v).
refine(Ynt YI g body inv price _(YHM w+1)s r t _ E Nt n W).
2:{ exists 0;split;[rewrite(proj1 WORD_ADD_0);exact I0|split;[lia|split;[intros;lia|split;[exact M|split;[reflexivity|lia]]]]]. }
intros st m z res u(v&Idx&Le&Done&Map&Dt& ->)Test NZ Fuel Run OK.
split;[intros k0 K0;exact(Pay(dec_clock st)_ _ _ Map Run OK K0)|].
pose proof(Yarx _ _ _ Step(dec_clock st)_ Idx)as Next;rewrite Run in Next.
destruct res as[res|];[destruct res;try lia;destruct Next|].
assert(Rv:near v).
{ destruct(YkbP i _ body(dec_clock st)u x b w Map Idx Must Run)as[Bn N];split;[exact Bn|exact(YkbO(dec_clock st)s b x _ w Bn Dt N)]. }
assert(Lt:v<YHM w)by(apply Enough;intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]).
exists(YHM w+1-(v+1));split;[lia|];exists(v+1);split;[rewrite YkXW;exact Next|].
split;[lia|split;[intros j J;destruct(N.eq_dec j v)as[->|D];[exact Rv|apply Done;lia]|]].
split;[exact(YQ _ _ _ _ Run Map)|split;[|reflexivity]].
rewrite<-Dt;exact(Ybi _ _ Fixed(dec_clock st)u None Run ltac:(cbn;auto)).
Qed.
End Reads.
Definition YkbQ(price:prog 64 ->option N) (e:exp 64)p:option N:=match e with|Cmp _(Var Local i)_=>match must i p with None=>None|Some(x,_,w)=>if andb(framed x p) (andb(0<?w) (andb(w<=?2^62) (YHM w<?dimword 64)))then match framed_stride i p,price p with|Some 1,Some n=>Some(YI(While e p)+(YI(While e p)+n)*(YHM w+1))|_,_=>None end else None end|_=>None end.
Theorem YkbR {F} price e p n:(forall q k,price q=Some k ->@Yci F YI q k) ->YkbQ price e p=Some n ->@Yci F YI(While e p)n.
Proof.
intros Pay Q;unfold YkbQ in Q;destruct e as[ | | | | | | | | | | |c a z| | | |];try discriminate Q;destruct a as[ |k i| | | | | | | | | | | | | |];try discriminate Q;destruct k;[|discriminate Q].
destruct(must i p)as[[[x b]w]|]eqn:Mu;[|discriminate Q];destruct(andb _ _)eqn:Ok in Q;[|discriminate Q].
apply andb_true_iff in Ok as[Fx Ok];apply andb_true_iff in Ok as[P0 Ok];apply andb_true_iff in Ok as[P1 P2];apply N.ltb_lt in P0,P2;apply N.leb_le in P1.
destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[k|]eqn:Pk;[|discriminate Q];injection Q as<-.
exact(read_loop c z i x b w p Mu Fx St P0 P1 k(Pay p k Pk)P2).
Qed.
End QW0.
Module QwW.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition lower(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition YkbS(L:list text)m T n e q:option N:=let body b:=option_map rc(price(known m T) (any_loop L m)n b[])in
lower(YkbQ body e q) (lower(YkXc body e q) (any_loop L m e q)).
Definition read_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (YkbS L(fst a) (snd a)n)n p l.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma YkbT a b p n:(forall k,a=Some k ->@Yci F YI p k) ->(forall k,b=Some k ->@Yci F YI p k) ->lower a b=Some n ->@Yci F YI p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[lower]in Q;try discriminate Q;injection Q as<-;[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_dec x y)as[-> | ->];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma YkbU n m T:@Ydt F(YaW m) ->List.Forall(row_fine F)T ->loops_ok(YkbS L m T n)F.
Proof.
intros Env All e q k Q;unfold YkbS in Q;cbv zeta in Q.
assert(Pay:forall b c,option_map rc(price(known m T) (any_loop L m)n b[])=Some c ->@Yci F YI b c).
{ intros b c P s r t j M E Nt W;destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (any_loop_ok F L Ls m Env)b s[]o M(knows_none F s)B r t j E Nt W)). }
refine(YkbT _ _ _ k _ _ Q);[intros c R;exact(YkbR _ e q c Pay R)|intros c Q'].
refine(YkbT _ _ _ c _ _ Q');intros c' R;[exact(YkXd _ e q c' Pay R)|exact(any_loop_ok F L Ls m Env e q c' R)].
Qed.
End Sound.
End QwW.
Module Qlq.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QJ Qx8 QtN QjJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls source_work YI.
 
Arguments meets {F}.
Arguments join_l {F}.
Arguments join_r {F}.
Arguments while_not_break {F}.
Arguments knows_kept {F}.
Arguments meets_scope {F}.
Arguments ranges_args {F}.
Ltac reveal:=cbn[rc].
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac done_with t:=split;[reveal;lia|t].
Lemma YkbV(x y:word 64):w2n(word_or x y)=N.lor(w2n x) (w2n y).
Proof.
unfold word_or;rewrite w2n_n2w;apply N.mod_small.
destruct(N.eq_dec(N.lor(w2n x) (w2n y))0)as[->|D];[reflexivity|].
change(dimword 64)with(2^64);apply N.log2_lt_pow2;[lia|];rewrite N.log2_lor.
assert(B:forall z:word 64,N.log2(w2n z)<64).
{ intro z;pose proof(w2n_lt z)as L;change(dimword 64)with(2^64)in L;destruct(N.eq_dec(w2n z)0)as[->|];[reflexivity|apply N.log2_lt_pow2;lia]. }
pose proof(B x);pose proof(B y);lia.
Qed.
 
Definition YkbW(l:renv) (e:exp 64):rng:=match e with|Op asm.Or[a;b;c;d]=>let z x:=N.size(snd(flat(range l x)))in(0,2^N.max(N.max(z a) (z b)) (N.max(z c) (z d))-1)
|_=>range l e end.
Lemma YkbX x y k:x<=y ->N.size y<=k ->x<2^k.
Proof. intros A K;eapply N.le_lt_trans;[exact A|eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]]. Qed.
Lemma YkbY {F} (s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(YkbW l e)v.
Proof.
intros K e v E;destruct e as[ | | | | | | | | |f es| | | | | |];try exact(range_sound s l K _ v E);destruct f;try exact(range_sound s l K _ v E).
destruct es as[|a[|b[|c[|d[|? ?]]]]];try exact(range_sound s l K _ v E);cbn[YkbW].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E];destruct(eval s c)as[vc|]eqn:Ec;[|discriminate E];destruct(eval s d)as[vd|]eqn:Ed;[|discriminate E].
pose proof(range_sound s l K a va Ea)as Ra;pose proof(range_sound s l K b vb Eb)as Rb;pose proof(range_sound s l K c vc Ec)as Rc;pose proof(range_sound s l K d vd Ed)as Rd.
destruct va as[[a0]|?|? ?],vb as[[b0]|?|? ?],vc as[[c0]|?|? ?],vd as[[d0]|?|? ?];try discriminate E.
apply flat_inside in Ra,Rb,Rc,Rd;cbn in E;injection E as<-.
set(x:=snd(flat(range l a)))in*;set(y:=snd(flat(range l b)))in*;set(z:=snd(flat(range l c)))in*;set(t:=snd(flat(range l d)))in*;clearbody x y z t.
set(k:=N.max(N.max(N.size x) (N.size y)) (N.max(N.size z) (N.size t))).
assert(L:w2n(word_or a0(word_or b0(word_or c0(word_or d0(n2w 0)))))<2^k).
{ rewrite !YkbV;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r.
repeat apply lor_below;[apply(YkbX _ x)|apply(YkbX _ y)|apply(YkbX _ z)|apply(YkbX _ t)];first[tauto|unfold k;lia]. }
apply inside_of;cbn[fst snd];split;[apply N.le_0_l|apply N.lt_le_pred in L;rewrite N.sub_1_r;exact L].
Qed.
Section Cost.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint cost(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(cost q(setr x(YkbW l e)l))
|Seq a b=>match cost a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match cost b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(cost b(refine e false l))else if 1<=?fst g then charged c(cost a(refine e true l))else
match cost a(refine e true l),cost b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(cost q)fuel l with Some r=>Some r|None=>match X l e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|Some(d,Some(_,(key,h)))=>match cost h(setr key top l)with None=>None|Some r=>Some {|rc:=c+n+rc r;rn:=join(Some(match d with Some(Local,x)=>setr x ret l|_=>l end)) (rn r);rb:=rb r;rr:=rr r|} end end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (cost q(setr x ret l))end|_=>None end.
End Cost.
Section Reached.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition YA1 f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yh f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,reached root start body s ->mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Hypothesis Ts:forall f args out,T f args=Some out ->YA1 f args out.
Definition YG5:=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,reached root start(While e q)s ->knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->k<=n.
Hypothesis Xs:YG5.
Lemma YT9 f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yh f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R Rb M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs Rb M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition YkbZ p(g:renv ->option result2):=forall(s:state 64 F)l o,reached root start p s ->mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->meets o r t k.
Lemma Ykba e q step next:YkbZ q step ->YkbZ(While e q)next ->YkbZ(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o Re M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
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
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-Ya7 in W;destruct(YaL YI q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
assert(Nz:w<>n2w 0)by(intro Q0;rewrite(proj2(bool_decide_spec _)Q0)in Z;discriminate Z);apply N.eqb_neq in C.
pose proof(reached_child _ _ _ _ _ _ Re(while_body_run e q s w V Nz C))as Rq.
pose proof(Step(dec_clock s)_ b Rq M Kr Sb ob u j B No J)as[Lb Out];pose proof(YQ _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaL YI(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yk8]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p(reached_child _ _ _ _ _ _ Re(while_next_run e q s w None u V Nz C B(or_introl eq_refl)))Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma Ykbb e q step n:YkbZ q step ->YkbZ(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o Re M K Q;rewrite turns_once in Q;[refine(Ykba e q step(fun _=>None)Step _ s l o Re M K Q);intros ? ? ? ? ? ? H;discriminate H|exact(Ykba e q step _ Step IH s l o Re M K Q)].
Qed.
Lemma Ykbc kind f args:match kind with Some(_,Some _)=>False|_=>True end ->YkbZ(panLang.Call kind f args) (cost T X fuel(panLang.Call kind f args)).
Proof.
intros NoH s l o Re M K Q r t k E Nt W;cbn[cost]in Q;cbv zeta in Q.
rewrite Ya7 in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;reveal;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YT9 f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;try destruct NoH;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
Qed.
Theorem Ykbd:forall p,YkbZ p(cost T X fuel p).
Proof.
fix IH 1;intros p s l o Re M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];pose proof(conj E(conj W Q))as Keep;cbn[cost]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(Ykbb e p(cost T X fuel p)fuel(IH p)s l o Re M K Tq r t k E Nt W)|].
destruct(X l e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs l e p n Xq s r t k Re K M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QPk.YaIR _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybi x(While e p)Fr s t None E Logic.I). }
all:rewrite Ya7 in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
assert(Rq:reached root start p(set_var x v s))by(refine(reached_child _ _ _ _ _ _ Re(dec_run x sh e p s v V _));apply bool_decide_spec in Sh;congruence).
rewrite<-Ya7 in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaL YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 Rq M(knows_set s l x _ v K(YkbY s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]);
(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YI(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YI(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(cost T X fuel p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaL YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(cost T X fuel q _);[|discriminate Q]|];injection Q as<-;reveal;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?Ya7,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km);
(destruct(rn a);[destruct(cost T X fuel q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?Ya7,J in W;destruct(YaL YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(cost T X fuel q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u A)) (YQ _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(cost T X fuel p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(cost T X fuel p _);[|discriminate Q];destruct(cost T X fuel q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w V))as Rq;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr,Rq;rewrite<-Ya7 in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaL YI q s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH q s(refine e false l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(cost T X fuel p _)as[a|];[|discriminate Q];destruct(cost T X fuel q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaL YI p s)as[j J];rewrite J in W;pay W;pose proof(fun b=>IH p s(refine e true l)b Rq)as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(cost T X fuel p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|exact Out]. }
destruct(cost T X fuel p _)as[a|]eqn:Pa;[|discriminate Q];destruct(cost T X fuel q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[reveal;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct kind as[[dst[[tag[key h]]|]]|];[|destruct Keep as(E0&W0&Q0);exact(Ykbc(Some(dst,None))f args I s l o Re M K Q0 r t k E0 Nt W0)|destruct Keep as(E0&W0&Q0);exact(Ykbc None f args I s l o Re M K Q0 r t k E0 Nt W0)].
{ unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel h _)as[p0|]eqn:P;[|destruct dst as[[[] ?]|];discriminate Q].
assert(Lo:rc o=YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+n+rc p0)by(destruct dst as[[[] ?]|];injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls sh)by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YT9 f args n ret args vs body ls sh s l ob u j Rw(reached_child _ _ _ _ _ _ Re(called_run(Some(dst,Some(tag,(key,h))))f args s body ls sh Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
- specialize(Out _ eq_refl);destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
destruct dst as[[[]x]|];injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);first[exact(join_l _(Some l) (rn p0)l eq_refl K)|exact(join_l _(Some(setr x ret l)) (rn p0)_ eq_refl(knows_set(set_locals(locals s)u)l x ret _ K Out))].
- match type of B with _=(Some(Exception ?a0 ?b0),_)=>rename a0 into tg;rename b0 into v end.
destruct(bool_decide(tg=tag))eqn:Tg;[destruct(FLOOKUP(eshapes s)tg)as[sx|]eqn:Sx;[destruct(bool_decide(shape_of v=sx) &&is_valid_value s Local key v)eqn:Vd|]|];try solve[injection E as<- <-;pay W;split;[lia|exact I]].
apply bool_decide_spec in Tg;subst tg;apply andb_true_iff in Vd as[Se Vd];apply bool_decide_spec in Se.
pose proof(reached_child _ _ _ _ _ _ Re(handler_run dst tag key h f args s body ls sh v u sx Ent B Sx Se Vd))as Rq.
destruct(YaL YI h(set_var key v(set_locals(locals s)u)))as[z Hz];rewrite Hz in W;pay W.
pose proof(IH h(set_var key v(set_locals(locals s)u))_ p0 Rq(YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l key top v K(top_all v))P r t z E Nt Hz)as[Lz Oz].
split;[lia|];destruct dst as[[[]x]|];injection Q as<-;cbn[rn rb rr];
(destruct r as[[]|];try exact Oz);destruct Oz as(mm&Em&Km);first[exact(join_r t(Some(setr x ret l)) (rn p0)mm Em Km)|exact(join_r t(Some l) (rn p0)mm Em Km)]. }
- unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(cost T X fuel p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Ent:entry_call s f args body ls ret')by(exists vs;split;[exact Args|unfold lookup_code;rewrite(proj1 M);split;[exact L|apply N.eqb_neq;exact C]]).
pose proof(YT9 f args n ret args vs body ls ret' s l ob u j Rw(reached_child _ _ _ _ _ _ Re(bound_run x sh f args p s body ls ret' Ent))M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh))eqn:S1;cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'))eqn:S2;[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaL YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
apply bool_decide_spec in S1,S2;exact(IH p(set_var x v(set_locals(locals s)u))_ p0(reached_child _ _ _ _ _ _ Re(continuation_run x sh f args p s body ls ret' v u Ent B S1 S2)) (YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Price.
 
Lemma Ykbe m w T:@Ydt F(YaW m) ->YiD root start(YaW w) ->List.Forall(row_fine F)T ->forall f args out,known w T f args=Some out ->YA1 f args out.
Proof.
intros Low Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;intros ps body sh D s vs _;refine(known_ok F m T Low All f args out _ ps body sh D s vs);unfold known;rewrite Q;reflexivity.
- destruct(YaW w f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh D s vs Re M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n D P s r t k Re M E Nt W)|intros v _;apply top_all].
Qed.
End Reached.
 
Definition Ykbf(X:renv ->exp 64 ->prog 64 ->option N) (F:Type):=forall l e q n,X l e q=Some n ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->k<=n.
Lemma Ykbg {F} root(start:state 64 F)X:Ykbf X F ->YG5 root start X.
Proof. intros H l e q n Q s r t k _;exact(H l e q n Q s r t k). Qed.
 
Theorem cost_sound {F} T X n p(s:state 64 F)l o:rows_ok T F ->Ykbf X F ->mapped s ->knows s l ->cost T X n p l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->meets o r t k.
Proof.
intros Ts Xs M K Q;refine(Ykbd p s T X n _(Ykbg p s X Xs)p s l o(reached_root p s)M K Q).
intros f args out H ps body sh D s0 vs _;exact(Ts f args out H ps body sh D s0 vs).
Qed.
Fixpoint covers lo(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(snd a=?18446744073709551615) (covers(snd a+1)r))end.
Lemma Ykbh l:forall lo n,covers lo l=true ->lo<=n ->n<=18446744073709551615 ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L H;[discriminate Q|];cbn[covers]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];unfold inside;rewrite Q1;lia.
- apply orb_true_iff in R as[R|R];[apply N.eqb_eq in R;lia|].
destruct(IH _ n R ltac:(lia)H)as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint split_price T X n x p(l:list rng):option N:=match l with[]=>Some 0|a::r=>match cost T X n p[(x,a)]with None=>None|Some o=>match split_price T X n x p r with Some d=>Some(N.max(rc o)d)|None=>None end end end.
 
Definition Ykbi(X:renv ->exp 64 ->prog 64 ->option N)T n(w:Yos)f:Yos:=match FLOOKUP Yh f with None=>w|Some(ps,(p,_))=>match cost(known w T)X n p[]with Some o=>w|+ (f,rc o)|None=>YPk w f end end.
Lemma Ykbj {A B} (step:A ->B ->A) (P:A ->Prop):(forall a b,P a ->P(step a b)) ->forall l a,P a ->P(List.fold_left step l a).
Proof. intros H;induction l as[|b r IH];intros a Q;[exact Q|exact(IH _(H a b Q))]. Qed.
Section Sinks.
Context {F:Type} (root:prog 64) (start:state 64 F) (m:Yos) (X:renv ->exp 64 ->prog 64 ->option N).
Hypothesis Env:@Ydt F(YaW m).
Hypothesis Xs:Ykbf X F.
Lemma Yajh T w n p o:List.Forall(row_fine F)T ->YiD root start(YaW w) ->cost(known w T)X n p[]=Some o ->Yb2 root start p(rc o).
Proof.
intros All Wn B s r t k Re M E Nt W.
exact(proj1(Ykbd root start _ _ n(Ykbe root start m w T Env Wn All) (Ykbg root start X Xs)p s[]o Re M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma Ykbk T n w f:List.Forall(row_fine F)T ->YiD root start(YaW w) ->YiD root start(YaW(Ykbi X T n w f)).
Proof.
intros All Wn;unfold Ykbi;destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|exact Wn].
destruct(cost _ _ _ _ _)as[o|]eqn:B;[|exact(YarT root start w f Wn)].
exact(Y8p root start w f ps p sh(rc o)Wn D(Yajh T w n p o All Wn B)).
Qed.
Lemma Ykbl T n fs w:List.Forall(row_fine F)T ->YiD root start(YaW w) ->YiD root start(YaW(List.fold_left(Ykbi X T n)fs w)).
Proof. intros All;exact(Ykbj(Ykbi X T n) (fun w=>YiD root start(YaW w)) (fun w f H=>Ykbk T n w f All H)fs w). Qed.
 
Lemma split_body T w n x p l c:List.Forall(row_fine F)T ->YiD root start(YaW w) ->covers 0 l=true ->split_price(known w T)X n x p l=Some c ->Yb2 root start p c.
Proof.
intros All Wn Cv Q s r t k Re M E Nt W.
assert(Kn:exists a,List.In a l/\knows s[(x,a)]).
{ destruct(FLOOKUP(locals s)x)as[v|]eqn:V.
- assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w0]|?|? ?];[|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]|exists(List.hd top l);destruct l;[discriminate Cv|split;[left;reflexivity|exact I]]].
destruct(Ykbh l 0(w2n w0)Cv ltac:(lia)ltac:(pose proof(w2n_lt w0)as Lt;change(dimword 64)with 18446744073709551616 in Lt;lia))as(a&Ia&Ha);exists a;split;[exact Ia|exact Ha]. }
destruct In0 as(a&Ia&Ra);exists a;split;[exact Ia|];intros y b u A L;cbn[rassoc]in A;destruct(Yey y x)as[->|];[|discriminate A].
injection A as<-;rewrite V in L;injection L as<-;exact Ra.
- exists(List.hd top l);split;[destruct l;[discriminate Cv|left;reflexivity]|].
intros y b u A L;cbn[rassoc]in A;destruct(Yey y x)as[->|];[rewrite V in L;discriminate L|discriminate A]. }
destruct Kn as(a&Ia&Kn).
assert(Pr:exists o,cost(known w T)X n p[(x,a)]=Some o/\rc o<=c).
{ clear -Q Ia;revert c Q Ia;induction l as[|b l IH];intros c Q Ia;[destruct Ia|];cbn[split_price]in Q.
destruct(cost(known w T)X n p[(x,b)])as[o|]eqn:P;[|discriminate Q];destruct(split_price _ _ _ _ _ l)as[d|];[|discriminate Q];injection Q as<-.
destruct Ia as[->|Ia];[exists o;split;[exact P|apply N.le_max_l]|].
destruct(IH d eq_refl Ia)as(o' &P' &L);exists o';split;[exact P'|exact(N.le_trans _ _ _ L(N.le_max_r _ _))]. }
destruct Pr as(o&P&L).
exact(N.le_trans _ _ _(proj1(Ykbd root start _ _ n(Ykbe root start m w T Env Wn All) (Ykbg root start X Xs)p s _ o Re M Kn P r t k E Nt W))L).
Qed.
End Sinks.
End Qlq.
Module Qwl.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Lower(Var Local i) (Var Local n)=>if framed n p then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YI(While e p)+(YI(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yci F YI p b ->mapped s ->
(forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Lower(Var Local i) (Var Local n)in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=YI(While e p)+(YI(While e p)+b)*hi.
Proof.
intros Fx St Pay M Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-YuD w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\m=rank st).
eapply N.le_trans with(m:=YI(While e p)+(YI(While e p)+b)*rank s);[|unfold rank;nia].
refine(Ynt YI e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;reflexivity]].
intros st m v res u(Map&Sn& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(Qdf.lower_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
pose proof(Yarx _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Ywj w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YQ _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybi _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- unfold rank;rewrite(Ywj w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yci F YI q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(framed n p)eqn:Fx;[|discriminate Q];destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M _ r t k E Nt W);intros w Wd.
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
 
Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkbS L m T n)n b[]))l e q) (YkbS L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Ydt F(YaW m) ->List.Forall(row_fine F)T ->Ykbf(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkbU F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkbS L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkbS L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaW(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yh(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydt F(YaW(fst a|+ (strlit f,rc o)))).
{ refine(Ymx(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaW(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End Qwl.
Module QwK.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Import Qwl.
Open Scope N_scope.
 
Fixpoint fills lo hi(l:list rng):bool:=match l with[]=>false|a::r=>andb(andb(fst a=?lo) (fst a<=?snd a)) (orb(hi<=?snd a) (fills(snd a+1)hi r))end.
Lemma Ykbm hi l:forall lo n,fills lo hi l=true ->lo<=n<=hi ->exists a,List.In a l/\inside a n.
Proof.
induction l as[|a r IH];intros lo n Q L;[discriminate Q|];cbn[fills]in Q;apply andb_true_iff in Q as[Q R];apply andb_true_iff in Q as[Q0 Q1];apply N.eqb_eq in Q0;pose proof(proj1(N.leb_le _ _)Q1)as Q2.
destruct(N.le_gt_cases n(snd a))as[Le|Gt].
- exists a;split;[left;reflexivity|];apply inside_of;lia.
- apply orb_true_iff in R as[R|R];[apply N.leb_le in R;lia|].
destruct(IH _ n R ltac:(lia))as(b&Ib&Hb);exists b;split;[right;exact Ib|exact Hb].
Qed.
Fixpoint merged(K:mlstring ->list rng ->option(N*rng))f pre(l:list rng):option(N*rng):=match l with[]=>None|a::r=>match K f(pre++[a])with None=>None|Some(n,x)=>match r with[]=>Some(n,x)|_=>match merged K f pre r with Some(m,y)=>Some(N.max n m,join_rng x y)|None=>None end end end end.
Lemma Ykbn K f pre l n x:merged K f pre l=Some(n,x) ->forall a,List.In a l ->exists m y,K f(pre++[a])=Some(m,y) /\m<=n/\forall v,ranged y v ->ranged x v.
Proof.
revert n x;induction l as[|a r IH];intros n x Q b Ib;[destruct Ib|];cbn[merged]in Q;destruct(K f(pre++[a]))as[[m y]|]eqn:Ka;[|discriminate Q].
destruct r as[|c r].
- injection Q as<- <-;destruct Ib as[<-|[]];exists m,y;split;[exact Ka|split;[apply N.le_refl|exact(fun _ H=>H)]].
- destruct(merged K f pre(c::r))as[[m' y']|];[|discriminate Q];injection Q as<- <-;destruct Ib as[<-|Ib].
+exists m,y;split;[exact Ka|split;[apply N.le_max_l|intros v;apply join_left]].
+destruct(IH _ _ eq_refl b Ib)as(m0&y0&K0&L0&R0);exists m0,y0;split;[exact K0|split;[exact(N.le_trans _ _ _ L0(N.le_max_r _ _))|intros v H;apply join_right,R0,H]].
Qed.
Lemma Ykbo F K f pre l lo hi out:rows_ok K F ->fills lo hi l=true ->(lo<=?hi)=true ->merged K f pre l=Some out ->row_ok F f(pre++[(lo,hi)])out.
Proof.
intros Rk Fl Lh Q ps body sh D s vs M Loc Sh V r t k E Nt W;destruct out as[n x].
apply List.Forall2_app_inv_l in V as(v1&v2&V1&V2& ->);inversion V2 as[|a0 v l0 l1 Rv Nil];subst;inversion Nil;subst.
assert(In0:exists a,List.In a l/\ranged a v).
{ destruct v as[[w]|?|? ?];try(destruct l as[|a l];[discriminate Fl|exists a;split;[left;reflexivity|exact I]]).
unfold ranged,inside in Rv;cbn[fst snd]in Rv;rewrite Lh in Rv;exact(Ykbm hi l lo(w2n w)Fl Rv). }
destruct In0 as(a&Ia&Ra);destruct(Ykbn K f pre l n x Q a Ia)as(m&y&Ka&Le&Rg).
destruct(Rk f(pre++[a]) (m,y)Ka ps body sh D s(v1++[v])M Loc Sh(List.Forall2_app V1(List.Forall2_cons _ _ Ra(List.Forall2_nil _)))r t k E Nt W)as[Lk Out].
cbn[fst snd]in*;split;[exact(N.le_trans _ _ _ Lk Le)|intros u Eu;exact(Rg u(Out u Eu))].
Qed.
Inductive order:=Do(x:step)|Merge(f:string) (pre:list rng) (lo hi:N) (l:list rng).
Definition Ykbp(L:list text) (a:state2) (o:order):state2:=match o with Do x=>take_cost L a x|Merge f pre lo hi l=>if andb(fills lo hi l) (lo<=?hi)then match merged(known(fst a) (snd a)) (strlit f)pre l with Some out=>(fst a,(strlit f,(pre++[(lo,hi)],out))::snd a)|None=>a end else a end.
Lemma Ykbq F L a o:texts_ok F L ->good F a ->good F(Ykbp L a o).
Proof.
intros Ls G;destruct o as[x|f pre lo hi l];cbn[Ykbp];[exact(cost_good F L Ls a x G)|].
destruct(andb _ _)eqn:Ok;[|exact G];apply andb_true_iff in Ok as[Fl Lh];destruct(merged _ _ _ _)as[out|]eqn:Q;[|exact G].
destruct G as[Env All];split;[exact Env|constructor;[|exact All]].
exact(Ykbo F _ _ _ _ _ _ _(known_ok F(fst a) (snd a)Env All)Fl Lh Q).
Qed.
Theorem Ykbr F L xs a:texts_ok F L ->good F a ->good F(List.fold_left(Ykbp L)xs a).
Proof. intros Ls;revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(Ykbq F L a x Ls G))]. Qed.
End QwK.
Module QdJo.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qqd Qa5U Qa2p Qa5S Qgt QjJ QUZ QK1.
Open Scope N_scope.
 
Definition YH1:=Ykay|+ (strlit "bls_fp_inv_raw",YarB).
Lemma YUM {F}:@Ydt F(YaW YH1).
Proof.
assert(D:FLOOKUP Yh(strlit "bls_fp_inv_raw")=Some([(strlit "a",YS0)],(Yar1,YS0)))by(vm_compute;reflexivity).
apply(@Ymx F Ykay _ _ _ _ _ Ykaz D).
intros s r t k M;exact(@YarA F _ checked_bls_inverse s M r t k).
Qed.
Definition Ykbs:list(nat*(mlstring*list rng)):=[(400%nat,(strlit "sha256_state_init",[top]));
(400%nat,(strlit "sha256_block",[top;top]));
(400%nat,(strlit "sha256_finish",[top;top]));
(400%nat,(strlit "sha256",[top;(48,48);top]));
(400%nat,(strlit "bls_fp_from_be48",[top]));
(400%nat,(strlit "bls_fp_lt_raw",[top;top]));
(400%nat,(strlit "mul64x64",[top;top]));
(400%nat,(strlit "bls_fp_sub_raw",[top;top]));
(400%nat,(strlit "bls_fp_mul",[top;top]));
(400%nat,(strlit "bls_fp_to_mont",[top]));
(400%nat,(strlit "bls_fp_decode64",[top;top]));
(400%nat,(strlit "bls_fp_is_zero",[top]));
(400%nat,(strlit "bls_fp_sqr",[top]));
(400%nat,(strlit "bls_fp_add_raw",[top;top]));
(400%nat,(strlit "bls_fp_add",[top;top]));
(400%nat,(strlit "bls_fp_eq",[top;top]));
(400%nat,(strlit "g1_on_curve",[top;top]));
(400%nat,(strlit "g1_decode",[top;top]));
(400%nat,(strlit "g1_copy",[top;top]));
(400%nat,(strlit "bls_fp_sub",[top;top]));
(400%nat,(strlit "g1_double",[top;top]));
(400%nat,(strlit "g1_set_inf",[top]));
(400%nat,(strlit "g1_add",[top;top;top]));
(400%nat,(strlit "bls_fp_inv",[top]));
(400%nat,(strlit "g1_normalize",[top;top]));
(400%nat,(strlit "bls_fp_from_mont",[top]));
(400%nat,(strlit "bls_fp_to_be48",[top;top]));
(400%nat,(strlit "bls_fp_encode64",[top;top]));
(400%nat,(strlit "g1_encode",[top;top]));
(400%nat,(strlit "bls_g1_add_exec",[top;top]));
(400%nat,(strlit "bls_g1_msm_discount",[top]));
(400%nat,(strlit "g1_mul",[top;top;top;(1,1)]));
(400%nat,(strlit "g1_mul",[top;top;top;(4,4)]));
(400%nat,(strlit "g1_is_inf",[top]));
(400%nat,(strlit "g1_subgroup_check",[top]));
(1%nat,(strlit "bls_g1_msm_exec",[top;top;top]));
(400%nat,(strlit "fp2_is_zero",[top]));
(400%nat,(strlit "fp2_set_zero",[top]));
(400%nat,(strlit "fp2_set_one",[top]));
(400%nat,(strlit "fp2_sqr",[top;top]));
(400%nat,(strlit "fp2_mul",[top;top;top]));
(400%nat,(strlit "fp2_add",[top;top;top]));
(400%nat,(strlit "fp2_eq",[top;top]));
(400%nat,(strlit "g2_on_curve",[top;top]));
(400%nat,(strlit "g2_decode",[top;top]));
(400%nat,(strlit "g2_is_inf",[top]));
(400%nat,(strlit "g2_copy",[top;top]));
(400%nat,(strlit "fp2_sub",[top;top;top]));
(400%nat,(strlit "fp2_copy",[top;top]));
(400%nat,(strlit "g2_double",[top;top]));
(400%nat,(strlit "g2_set_inf",[top]));
(400%nat,(strlit "g2_add",[top;top;top]));
(400%nat,(strlit "bls_fp_neg",[top]));
(400%nat,(strlit "fp2_inv",[top;top]));
(400%nat,(strlit "g2_normalize",[top;top]));
(400%nat,(strlit "g2_encode",[top;top]));
(400%nat,(strlit "bls_g2_add_exec",[top;top]));
(400%nat,(strlit "bls_g2_msm_discount",[top]));
(1000%nat,(strlit "g2_mul",[top;top;top;(4,4)]));
(1000%nat,(strlit "g2_mul",[top;top;top;(10,10)]));
(400%nat,(strlit "g2_subgroup_check",[top]));
(1%nat,(strlit "bls_g2_msm_exec",[top;top;top]));
(400%nat,(strlit "fp6_set_one",[top]));
(400%nat,(strlit "fp6_set_zero",[top]));
(400%nat,(strlit "fp12_set_one",[top]));
(400%nat,(strlit "fp2_mul_xi",[top;top]));
(400%nat,(strlit "fp6_mul",[top;top;top]));
(400%nat,(strlit "fp6_add",[top;top;top]));
(400%nat,(strlit "fp6_sub",[top;top;top]));
(400%nat,(strlit "fp6_mul_v",[top;top]));
(400%nat,(strlit "fp12_mul",[top;top;top]));
(400%nat,(strlit "fp2_neg",[top;top]));
(400%nat,(strlit "pair_doubling_step",[top;top]));
(400%nat,(strlit "fp2_scale",[top;top;top]));
(400%nat,(strlit "pair_ell",[top;top;top;top]));
(400%nat,(strlit "pair_addition_step",[top;top;top;top]));
(400%nat,(strlit "fp6_copy",[top;top]));
(400%nat,(strlit "fp6_neg",[top;top]));
(400%nat,(strlit "fp12_conj",[top;top]));
(400%nat,(strlit "pair_miller_loop",[top;top;top;top]));
(400%nat,(strlit "pair_accumulate",[top;top;top]));
(400%nat,(strlit "fp6_inv",[top;top]));
(400%nat,(strlit "fp12_inv",[top;top]));
(400%nat,(strlit "fp2_conj",[top;top]));
(400%nat,(strlit "fp12_frob",[top;top]));
(400%nat,(strlit "fp12_copy",[top;top]));
(400%nat,(strlit "fp12_pow_absx",[top;top]));
(400%nat,(strlit "fp12_exp_x",[top;top]));
(400%nat,(strlit "fp12_final_exp",[top;top]));
(400%nat,(strlit "fp12_is_one",[top]));
(1%nat,(strlit "bls_pairing_exec",[top;top;top]));
(400%nat,(strlit "bls_fp_pow",[top;top;(6,6)]));
(400%nat,(strlit "swu_sqrt_division_fp",[top;top]));
(400%nat,(strlit "bls_fp_sgn0",[top]));
(400%nat,(strlit "swu_g1",[top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(11,11);top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(12,12);top;top]));
(400%nat,(strlit "iso_horner_fp",[top;(16,16);top;top]));
(400%nat,(strlit "iso_map_g1",[top;top]));
(400%nat,(strlit "map_fp_to_g1",[top;top]));
(400%nat,(strlit "bls_map_fp_to_g1_exec",[top;top]));
(1000%nat,(strlit "fp2_pow",[top;top;top;(12,12)]));
(400%nat,(strlit "swu_sqrt_division_fp2",[top;top;top]));
(400%nat,(strlit "fp2_sgn0",[top]));
(400%nat,(strlit "swu_g2",[top;top]));
(400%nat,(strlit "iso_horner_fp2",[top;top;(4,4);top;top]));
(400%nat,(strlit "iso_map_g2",[top;top]));
(400%nat,(strlit "map_fp2_to_g2",[top;top]));
(400%nat,(strlit "bls_map_fp2_to_g2_exec",[top;top]));
(400%nat,(strlit "bls_fp_is_high",[top]));
(400%nat,(strlit "kzg_decompress_g1",[top;top]));
(400%nat,(strlit "kzg_load_g1",[top;top]));
(400%nat,(strlit "kzg_neg_scalar",[top;top]));
(400%nat,(strlit "g2_neg",[top;top]));
(400%nat,(strlit "kzg_verify",[top;top;top;top]));
(400%nat,(strlit "kzg_point_evaluation_exec",[top;top]))].
Definition YJv:list row:=Eval vm_compute in List.fold_left(Ykb0 YH1)Ykbs Ykb2.
Lemma Ykbt:list_eqb Ykb4(List.fold_left(Ykb0 YH1)Ykbs Ykb2)YJv=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma curve_checked:List.fold_left(Ykb0 YH1)Ykbs Ykb2=YJv.
Proof. exact(Ykb6 _ row_same _ _ Ykbt). Qed.
Theorem YWm {F}:List.Forall(row_fine F)YJv.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkbA YH1 Ykbs YUM Ykb2 YkbB)_ curve_checked). Qed.
Lemma Ykbu {F} p n:match record_body YH1 YJv 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yci F YI p n.
Proof.
destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ YUM YWm) (YkXf F _ _ 400 YUM YWm)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
End QdJo.
Module QdJp.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbR Qat QN QT QQ QbM QcB Qqd QjJ QUZ QK1.
Open Scope N_scope.
 
Definition Ykbv:N:=97357413.
Theorem Ykbw {F}:@Yci F YI(Yi guestFn_pre_alt_bn128_add)Ykbv.
Proof. refine(YkbC F Ykb2 _ _ YkbB _);vm_cast_no_check(eq_refl true). Qed.
Definition Ykbx:N:=237851970.
Theorem Ykby {F}:@Yci F YI(Yi guestFn_pre_alt_bn128_mul)Ykbx.
Proof. refine(YkbC F Ykb2 _ _ YkbB _);vm_cast_no_check(eq_refl true). Qed.
 
End QdJp.
Module QdJq.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbR Qat QN QT QQ QbM QcB Qqd QjJ QUZ QK1 QdJo QdJp.
Open Scope N_scope.
 
Definition Ykbz:N:=325676997.
Theorem Ykc0 {F}:@Yci F YI(Yi guestFn_pre_bls_g1_add)Ykbz.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc1:N:=27516779231976984.
Theorem Ykc2 {F}:@Yci F YI(Yi guestFn_pre_bls_g1_msm)Ykc1.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc3:N:=326244772.
Theorem Ykc4 {F}:@Yci F YI(Yi guestFn_pre_bls_g2_add)Ykc3.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc5:N:=44941879462507839.
Theorem Ykc6 {F}:@Yci F YI(Yi guestFn_pre_bls_g2_msm)Ykc5.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc7:N:=88251401443984480.
Theorem Ykc8 {F}:@Yci F YI(Yi guestFn_pre_bls_pairing)Ykc7.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition Ykc9:N:=349605277.
Theorem YkcA {F}:@Yci F YI(Yi guestFn_pre_bls_map_fp_to_g1)Ykc9.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition YkcB:N:=876196812.
Theorem YkcC {F}:@Yci F YI(Yi guestFn_pre_bls_map_fp2_to_g2)YkcB.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
Definition YkcD:N:=2797778455.
Theorem YkcE {F}:@Yci F YI(Yi guestFn_pre_kzg_point_evaluation)YkcD.
Proof. apply Ykbu;vm_cast_no_check(eq_refl true). Qed.
 
End QdJq.
Module QdJr.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa6Y Qa6a Qa6X Qa6b.
Import alignment.
Import Qa6c Qa6Z Qbp Qa6C QbM QcS QaA1 Qa9s QaA0 Qa6e Qa6d Qa6f Qa6T QCG Qau QSV.
Import Parameters SourceSemantics.
Import alignment.
Import Qh0 QaA2 Qa6U Qvy QaL QaJL QtM QaJN QaJM Qad QZ QaJO Qa9z.
Open Scope N_scope.
 
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YkcF:=46612724385215.
Definition YkcG:=YI YMD+(YI YMD+(before+YkcF))*14.
Hypothesis Before:@Yci F YI(before_mark YazN YEo)before.
Hypothesis Finish:@Yci F YI Yb3g finish.
Hypothesis Start:@Yci F YI(before_mark Yb3e Qa6C.inverse_body)start.
Local Opaque YEo YKt YaW YC6 source_work evaluate.
Lemma YkcH(s t:state 64 F)r k:mapped s ->YbOy s ->evaluate(YEo,s)=(r,t) ->r<>Some TimeOut ->source_work YI YEo s=Some k ->k<=before+YkcF.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YkcF;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaL YI YKt u)as(j&J).
destruct(Yao2 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOz _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPM u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YkcF;lia.
Qed.
Lemma YkcI(s t:state 64 F)r k:mapped s ->YbPQ s ->evaluate(YMD,s)=(r,t) ->r<>Some TimeOut ->source_work YI YMD s=Some k ->k<=YkcG.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPQ st/\n=1+YWu st).
assert(B:k<=YI YMD+(YI YMD+(before+YkcF))*(1+YWu s)).
{ eapply(Ynt YI YazJ YEo inv(before+YkcF));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcA7 _ _ _ _ _ _ _ Init)as At.
assert(A:YbOy(dec_clock st))by(apply YbPR;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YkcH(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb02 _ _ _ Run)].
exists(1+YWu u);split.
- pose proof(YbPO(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YWu(dec_clock st)=YWu st).
{ unfold YWu;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiN;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YQ _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPT(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YkcG;pose proof(YazL s);nia.
Qed.
Local Opaque YMD Yb3g.
Lemma YkcJ(s t:state 64 F)r k:mapped s ->YbPQ s ->evaluate(Yb3f,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb3f s=Some k ->k<=1+YkcG+finish.
Proof.
intros M I E NT W;rewrite Yb3h in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(YMD,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaL YI YMD s)as(j&J).
pose proof(YkcI _ _ _ _ M I Loop NT J);rewrite<-!Ya7,J in W;injection W as<-;change(1+j<=1+YkcG+finish);lia.
- destruct(YaL YI YMD s)as(j&J).
pose proof(YkcI _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaL YI Yb3g mid)as(h&H).
pose proof(Finish mid r t h(YQ _ _ _ _ Loop M)E NT H).
rewrite<-!Ya7,J,H in W;injection W as<-;change(1+(j+h)<=1+YkcG+finish);lia.
Qed.
Theorem YkcK(s t:state 64 F)r k:mapped s ->YcAA s ->evaluate(Qa6C.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI Qa6C.inverse_body s=Some k ->k+1<=start+(1+YkcG+finish).
Proof.
intros M Init E NT W;exact(Yb3d _ _ _ _ start(1+YkcG+finish)s r t k Yb3i Start ltac:(lia)
(fun u P Mu r' t' j=>YkcJ u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YkcL(s t:state 64 F)r k:mapped s ->evaluate(Qa6C.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI Qa6C.inverse_body s=Some k ->k+1<=start+(1+YkcG+finish).
Proof.
intros M E NT W;apply(YkcK s t r k M);try assumption.
intros u Path;destruct(YcAI s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YQr List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPW st u hp Map Ptr Init)as Dom.
assert(Space:Yb2u hp).
{ split;[exact(proj1(YCp _ Dom))|split;[rewrite(YcAK hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YL2 hp Dom)]]. }
refine(YcAC u hp _ Space(Yb3m st u hp(YcAM st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YSF _ _ _ _ _ Init _ _(reached_root Yb2x st))).
Qed.
End Sharp.
End QdJr.
Module QdJs.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Open Scope N_scope.
Import QcB Qa5U QdJl QnX.
Local Opaque evaluate source_work.
Import Qbp Qa6A Qa3d Qa69 Qa6C Qa6e QSV QdJr.
 
Definition YkcM:list step:=[Row 40 "is_zero_bytes" [top;(0,32)];Row 40 "fq_poly_deg" [top;(0,13)];Row 420 "memzero" [top;(0,416)];Row 420 "memzero" [top;(0,384)];Row 420 "memcpy" [top;top;(0,416)];Row 420 "memcpy" [top;top;(0,384)]].
Definition YkcN:state2:=List.fold_left(take trial_text)YkcM(YK4,[]).
Definition YkcO n p:=option_map rc(plan_price trial_text YkcN n p[]).
Definition before_price:N:=96977246.
Definition finish_price:N:=97006425.
Definition start_price:N:=55499.
Lemma YkcP F:good F YkcN.
Proof. unfold YkcN;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarS F)|constructor]. Qed.
Example straight_checked:(YkcO 420(before_mark YazN YEo),YkcO 420 Yb3g,YkcO 420(before_mark Yb3e Qa6C.inverse_body))=(Some before_price,Some finish_price,Some start_price).
Proof. vm_compute;reflexivity. Qed.
Definition YkcQ:N:=Eval vm_compute in start_price+(1+YkcG before_price+finish_price).
Section Sound.
Context {F:Type}.
Local Opaque YK4 YaW YkcN.
Lemma YkcR n p c:YkcO n p=Some c ->@Yci F YI p c.
Proof.
unfold YkcO,plan_price;destruct(price _ _ n p[])as[o|]eqn:B;intros[= <-]s r t k M E Nt W.
destruct(YkcP F)as[Env All].
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Theorem YkcS:@Yci F YI(Yi guestFn_fq12_inv)YkcQ.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YkcL before_price finish_price start_price(YkcR _ _ _ A) (YkcR _ _ _ C) (YkcR _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YkcG before_price+finish_price))with YkcQ in L;lia.
Qed.
End Sound.
End QdJs.
Module QdJt.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qqd Qa5U QdJk QhI Qoe Qgt QjJ QUZ QK1 QdJs.
Open Scope N_scope.
 
Definition fast_table:=Ykay|+ (strlit "fq12_inv",YkcQ).
Lemma YkcT {F}:@Ydt F(YaW fast_table).
Proof.
assert(D:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(Ymx _ _ _ _ _ _ Ykaz D YkcS).
Qed.
Definition YkcU:list row:=Eval vm_compute in List.fold_left(Ykb0 fast_table)Ykb1([]:list row).
Lemma YkcV:list_eqb Ykb4(List.fold_left(Ykb0 fast_table)Ykb1[])YkcU=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma fast_checked:List.fold_left(Ykb0 fast_table)Ykb1[]=YkcU.
Proof. exact(Ykb6 _ row_same _ _ YkcV). Qed.
Theorem YkcW {F}:List.Forall(row_fine F)YkcU.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkbA fast_table Ykb1 YkcT[] (List.Forall_nil _))_ fast_checked). Qed.
Lemma YkcX {F} m T p n:@Ydt F(YaW m) ->List.Forall(row_fine F)T ->match record_body m T 400 p[]with Some o=>rc o=?n|None=>false end=true ->@Yci F YI p n.
Proof.
intros Env All;destruct(record_body _ _ _ _ _)as[o|]eqn:B;intros Q s r t k M E Nt W;[|discriminate Q];apply N.eqb_eq in Q;subst n.
exact(proj1(price_sound _ _ 400 F(known_ok F _ _ Env All) (YkXf F _ _ 400 Env All)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Definition YkcY:N:=1464665194170740573.
Lemma YkcZ:match record_body fast_table YkcU 400(Yi guestFn_pre_alt_bn128_pairing_check) []with Some o=>rc o=?YkcY|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem Ykca {F}:@Yci F YI(Yi guestFn_pre_alt_bn128_pairing_check)YkcY.
Proof. exact(YkcX fast_table YkcU(Yi guestFn_pre_alt_bn128_pairing_check)YkcY YkcT YkcW YkcZ). Qed.
End QdJt.
Module QdJu.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq Qa1W QdJ2 QbM Qa1R QdJ3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Local Transparent Yh guestAst.
Lemma mod_decl:YlN(strlit "u256_mod") [(strlit "a",quad);(strlit "b",quad)] (Yi guestFn_u256_mod)quad.
Proof. look_up. Qed.
Lemma Ykcb:YlN(strlit "u256_mulmod") [(strlit "a",quad);(strlit "b",quad);(strlit "m",quad)] (Yi guestFn_u256_mulmod)quad.
Proof. look_up. Qed.
Lemma field_decl:YlN(strlit "fn_mul") [(strlit "a",quad);(strlit "b",quad)] (Yi guestFn_fn_mul)quad.
Proof. look_up. Qed.
Lemma Ykcc:YlN(strlit "mul64x64") [(strlit "a",One);(strlit "b",One)] (Yi guestFn_mul64x64) (Comb[One;One]).
Proof. look_up. Qed.
Lemma full_decl:YlN(strlit "u256_mul_full") [(strlit "a",quad);(strlit "b",quad)] (Yi guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. look_up. Qed.
Lemma Ykcd:YlN(strlit "u256_add_carry") [(strlit "a",quad);(strlit "b",quad)] (Yi guestFn_u256_add_carry) (Comb[One;One;One;One;One]).
Proof. look_up. Qed.
Local Opaque Yh guestAst.
 
Definition Ykce:spec:=fun vs w kx kr=>(forall k,k<=YkQj ->kx k) /\([One;One;quad]=List.map(shape_of(a:=64))vs ->tracked YkQg YkQj(fun _ _ _ _=>True)vs w kx kr).
Lemma Ykcf F:@spec_ok F(strlit "digits_divmod")Ykce.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&H);refine(YkQk F ps body sh D s w vs kx kr M W L Sh(H _)).
pose proof YkQa as E;unfold YlN in E;rewrite E in D;injection D as<- _ _;exact Sh.
Qed.
Definition mod_price:N:=YkQn+100.
Theorem Ykcg F:@Yci F YI(Yi guestFn_u256_mod)mod_price.
Proof.
refine(YsU F[(strlit "u256_divmod",Ygf YkQn)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(YxX F _ _ _ _ _ YkQe(word_work F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_mod;cbn[Yi body].
wwalk;unfold after,mod_price in*;try lia.
Qed.
Definition mod_table:specs:=[(strlit "digits_divmod",Ykce);(strlit "u256_mod",Ygf mod_price);(strlit "u256_to_digits",Ygf 200);
(strlit "mul64x64",Ygf 200);(strlit "u256_mul_full",Ygf 5000);(strlit "u256_add_carry",Ygf 500)].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[apply Ykcf|apply specs_cons;[exact(YxX F _ _ _ _ _ mod_decl(Ykcg F))|]].
apply specs_cons;[eapply(fixed_low F _ 200 _ _ _ _ YkQE);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ Ykcc);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ full_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ Ykcd);[vm_compute;reflexivity|vm_compute;discriminate]|apply specs_nil].
Qed.
Definition Ykch:N:=mod_price+20000.
Ltac fin4 H:=try(apply H;unfold after,Ykch,mod_price,YkQn,YkQj,YTS,round_price in*;lia).
Lemma third_quad(x y z:panSem.v 64):[One;One;quad]=List.map(shape_of(a:=64)) [x;y;z] ->quad=shape_of z.
Proof. intro S;cbn[List.map]in S;exact(f_equal(fun l=>match l with[_;_;q]=>q|_=>One end)S). Qed.
Lemma nonzero_quad(a b c d:word 64):(if word_cmp Equal(word_or a(word_or b(word_or c(word_or d(n2w 0))))) (n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->~(a=n2w 0/\b=n2w 0/\c=n2w 0/\d=n2w 0).
Proof. intros E(-> & -> & -> & ->);vm_compute in E;discriminate E. Qed.
Ltac nonzero:=match goal with|- four(panSem.RStruct[panSem.Val(Word ?a);_;_;_])_=>match goal with E:(if word_cmp Equal(word_or a(word_or ?b(word_or ?c(word_or ?d _))))_ then _ else _)=_|- _=>exact(nonzero_quad a b c d E)end end.
Ltac modulus:=match goal with|Bad:quad<>_|- Ykce _ _ _ _=>split;[|let S:=fresh "Shp" in intro S;exfalso;exact(Bad(third_quad _ _ _ S))]
| |- Ykce _ _ _ _=>split;[|intros _;split;[split;[vm_compute;discriminate|]|split]]end.
Theorem Ykci F:@Yci F YI(Yi guestFn_u256_mulmod)Ykch.
Proof.
refine(YsU F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykch);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykch).
assert(Hx:forall k,k<=Ykch ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Ykch ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykch)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_mulmod,mod_table;cbn[Yi body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Theorem Ykcj F:@Yci F YI(Yi guestFn_u256_addmod)Ykch.
Proof.
refine(YsU F mod_table 40 _[strlit "a";strlit "b";strlit "m"]_(mod_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|m[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykch);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykch).
assert(Hx:forall k,k<=Ykch ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=Ykch ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykch)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_addmod,mod_table;cbn[Yi body].
destruct(classic(quad=shape_of m))as[Good|Bad];[destruct(quad_words m Good)as(m0&m1&m2&m3& ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Definition Ykck:N:=Ykch+100.
Theorem Ykcl F:@Yci F YI(Yi guestFn_fn_mul)Ykck.
Proof.
refine(YsU F[(strlit "u256_mulmod",Ygf Ykch)]40 _[strlit "a";strlit "b"]_ _ _).
{ apply specs_cons;[exact(YxX F _ _ _ _ _ Ykcb(Ykci F))|apply specs_nil]. }
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
unfold guestFn_fn_mul;cbn[Yi body].
wwalk;unfold after,Ykck in*;try lia.
Qed.
End QdJu.
Module QdJv.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Local Transparent Yh guestAst.
Lemma shift_decl:YlN(strlit "nlz32") [(strlit "x",One)] (Yi guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:YlN(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yi guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yh guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512/\l=upd x(ValWord(n2w i))E/\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m/\l=upd x(ValWord(n2w i))E/\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply Yvx in G;cbn[word_cmp]in G;rewrite Yq6,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m/\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32/\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply Yvx in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as ->by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite<-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite Yq6 in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YkQF ?v|- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with|- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.  
Definition big_price:N:=513*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in*;lia).
Ltac fields:=progress(repeat match goal with|-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in*;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|]
| |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc]
| |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with|-context[(n2w ?i-n2w 1)%w]=>rewrite(YkQI i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with|- _/\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n/\w2n n<=w2n m/\w2n m<=512|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked three_words 4000(fun _ _ v _=>YkQF v));(strlit "nlz32",Ygf 200)].
Lemma fixed_low F f n m ps body sh:YlN f ps body sh ->YamP f=Some m ->m<=n ->@spec_ok F f(Ygf n).
Proof.
intros D P Le;refine(YxX F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@YamQ F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YkQK|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]end.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[q]|?|? ?] [|[[r]|?|? ?] [|[[u]|?|? ?] [|[[m]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|[[un]|?|? ?] [|[[vn]|?|? ?] [|? ?]]]]]]]]];try discriminate Sh;clear Sh;destruct Few as(N1&NM&Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yi body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
- lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u1 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear i Le a Pay;intros l u2 a(i&Le& -> &Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(down_with l(strlit "j") (strlit "i")big_round(513*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=513*big_round+130000)by(unfold big_round in*;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in*;lia).
lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32|-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh&rh&g&Small& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try match goal with|L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in*;cbv iota in*;lia| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in*;lia]end.
 
all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(up_state l(strlit "j")513 60(513*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(up_state l(strlit "i")n 100(513*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in*;lia.
Qed.
End QdJv.
Module QdJw.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QbM QcB Qa5U QjJ QdJl QnX QdJv.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition row_spec(args:list rng) (c:N) (out:rng):spec:=fun vs w kx kr=>List.Forall2 ranged args vs/\(forall k,k<=c ->kx k) /\forall v w' k,k<=c ->ranged out v ->kr v w' k.
Lemma Ykcm F f args c out:row_ok F f args(c,out) ->@spec_ok F f(row_spec args c out).
Proof.
intros R ps body sh D s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
destruct(R ps body sh D s vs M L Sh A r t k E Nt K)as[Le Out];cbn[fst snd]in Le,Out.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YJf|exact(Hr _ _ _ Le(Out _ eq_refl))].
Qed.
Lemma Ykcn F f args c out:@spec_ok F f(row_spec args c out) ->row_ok F f args(c,out).
Proof.
intros R ps body sh D s vs M L Sh A r t k E Nt K;cbn[fst snd].
pose proof(R ps body sh D s _ vs(fun k=>k<=c) (fun v _ k=>k<=c/\ranged out v)M(YJf F s)L Sh(conj A(conj(fun k H=>H) (fun v _ k H O=>conj H O)))r t k E Nt K)as Q.
destruct r as[[]|];try(split;[exact Q|intros v1 X;discriminate X]).
destruct Q as(w' &_&Le&O);split;[exact Le|intros v0 X;injection X as<-;exact O].
Qed.
 
Definition length_state:state2:=take trial_text(YK4,[]) (Row 600 "digits_len" [top;(0,512)]).
Lemma Ykco F:good F(YK4,[]).
Proof. split;[exact(@YarS F)|constructor]. Qed.
Lemma Ykcp F:good F length_state.
Proof. unfold length_state;apply take_good;[apply trial_text_ok|apply Ykco]. Qed.
Definition length_price:N:=11271.
Example Ykcq:snd length_state=[(strlit "digits_len",([top;(0,512)],(length_price,(0,512))))].
Proof. vm_compute;reflexivity. Qed.
Definition copy_price:N:=Eval vm_compute in match YaW YK4(strlit "memcpy")with Some n=>n|None=>0 end.
Definition clear_price:N:=Eval vm_compute in match YaW YK4(strlit "memzero")with Some n=>n|None=>0 end.
Example leaves_checked:(YaW YK4(strlit "memcpy"),YaW YK4(strlit "memzero"))=(Some copy_price,Some clear_price).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh guestAst.
Lemma Ykcr:YlN(strlit "bn_mod") [(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "r",One);(strlit "q",One);(strlit "un",One);(strlit "vn",One)] (Yi guestFn_bn_mod)One.
Proof. look_up. Qed.
Lemma copy_decl:YlN(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yi guestFn_memcpy)One.
Proof. look_up. Qed.
Lemma clear_decl:YlN(strlit "memzero") [(strlit "dst",One);(strlit "n",One)] (Yi guestFn_memzero)One.
Proof. look_up. Qed.
Local Opaque Yh guestAst YK4 YaW length_state.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,512)]length_price(0,512));(strlit "memcpy",Ygf copy_price);(strlit "memzero",Ygf clear_price);
(strlit "bn_divmnu",tracked big_args big_price(fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec|apply specs_nil]]]].
- pose proof(proj2(Ykcp F))as R;rewrite Ykcq in R;exact(Ykcm F _ _ _ _(List.Forall_inv R)).
- refine(YxX F _ _ _ _ _ copy_decl _);exact(@YarS F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(YxX F _ _ _ _ _ clear_decl _);exact(@YarS F _ _ _ _ _ clear_decl(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=big_price+copy_price+clear_price+length_price+1000.
Definition mod_args:list rng:=[top;(0,512);top;(1,512);top;top;top;top].
Lemma Ykcs a b n:inside(a,b)n ->a<=b ->a<=n<=b.
Proof. unfold inside;cbn[fst snd];intros H L;destruct(N.leb_spec a b);[exact H|lia]. Qed.
End QdJw.
Module QdJx.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QbM QcB Qa5U QjJ QdJl QnX QdJv QdJw.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work YK4 YaW length_state.
 
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r/\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)Ykcr eq_refl).
intros vs w kx kr Sh(A&Hx&Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u&v1& -> &S1);destruct(next_word _ _ S1)as(m&v2& -> &S2);destruct(next_word _ _ S2)as(v&v3& -> &S3);destruct(next_word _ _ S3)as(n&v4& -> &S4);destruct(next_word _ _ S4)as(r&v5& -> &S5);destruct(next_word _ _ S5)as(q&v6& -> &S6);destruct(next_word _ _ S6)as(un&v7& -> &S7);destruct(next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply Ykcs in M1;[|lia];apply Ykcs in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yi body].
Ltac guards:=match goal with|- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in*;lia|apply Hr;unfold after,mod_price in*;lia].
Ltac value:=match goal with|- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate]
|H:ranged(0,512) (panSem.Val(Word _)) |- _=>apply Ykcs in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
 
match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0|- big_args _ _=>apply YAJ in L;cbn[word_cmp]in L;rewrite Yq6 in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(Ykcn F _ _ _ _(bn_mod_spec F)). Qed.
Definition sharp_plan:list step:=[Row 2 "bit_length64" [top];Row 10 "u256_bit_length" [top];Row 2 "bit_length64" [(1,255)];Row 40 "u256_from_be" [top;(0,32)];Row 10 "min" [(32,32);(0,1024)];Row 1100 "be_top_bit" [top;(0,1024)];Row 10 "max" [(0,512);(0,512)];Row 600 "digits_len" [top;(0,256)];Row 1100 "bn_from_be" [top;(0,1024);top];Row 1100 "bn_mul" [top;(0,256);top;(0,256);top];Row 1100 "bn_to_be" [top;(0,256);top;(0,1024)];Row 8200 "modexp" [top;(0,1024);top;(0,1024);top;(0,1024);top];Sink 2 "pre_modexp"].
Definition sharp_state:state2:=List.fold_left(take trial_text)sharp_plan(YK4,[mod_row]).
Definition Ykct:N:=2270977039220978350.
Example sharp_checked:YaW(fst sharp_state) (strlit "pre_modexp")=Some Ykct.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh guestAst.
Lemma Ykcu:FLOOKUP Yh(strlit "pre_modexp")=Some([],(Yi guestFn_pre_modexp,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Theorem Ykcv {F}:@Yci F YI(Yi guestFn_pre_modexp)Ykct.
Proof.
assert(G:good F sharp_state).
{ unfold sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarS F)|constructor;[exact(mod_row_fine F)|constructor]]. }
exact(proj1 G _ _ _ _ _ Ykcu sharp_checked).
Qed.
End QdJx.
Module QdJy.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbR Qa5K Qa2s Qa21 QdP Qjb QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition low_carry(w:word 64):Prop:=w2n w<2^32.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-2^32<=w2n w.
Lemma Ykcw a b:a<=N.lor a b.
Proof. apply N.ldiff_le;apply N.bits_inj;intro n;rewrite N.ldiff_spec,N.lor_spec,N.bits_0;destruct(N.testbit a n),(N.testbit b n);reflexivity. Qed.
Lemma Ykcx(w:word 64):small_carry(word_asr w 32).
Proof.
assert(L:w2n(word_lsr w 32)<2^32).
{ pose proof(w2n_lt w)as B;change(dimword 64)with(2^64)in B;rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;change(2^32*2^32)with(2^64);exact B. }
unfold word_asr;destruct(word_msb w);[right|left;exact L].
rewrite YkbV;change(w2n(word_lsl word_T(dimindex 64-N.min 32(dimindex 64)):word 64))with(2^64-2^32);apply Ykcw.
Qed.
Section Loops.
Context {F:Type}.
 
Definition held neg(s:state 64 F)n:=mapped s/\exists a b c d w,Yir s r_key[a;b;c;d] /\Ya s c_key w/\n=1+Y5d neg w(limbs_value[a;b;c;d]).
Lemma Ykcy neg(s u:state 64 F)n v:held neg s n ->eval s(YXG neg)=Some(ValWord v) ->v<>n2w 0 ->evaluate(YF8 neg,dec_clock s)=(None,u) ->exists m,m<n/\held neg u m.
Proof.
intros(M&a&b&c&d&cw&R&C& ->)G Nz E;destruct(Yaq8 _ _ _ G Nz)as(w&W&Pos).
assert(cw=w)as ->by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',Yir u r_key[i;j;k';l] /\Ya u c_key w' /\Y5d neg w' (limbs_value[i;j;k';l])<Y5d neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yaq1(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yaq4(dec_clock s)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i&j&k' &l&w' &Rt&Wt&Lt);exists(1+Y5d neg w' (limbs_value[i;j;k';l]));split;[lia|].
split;[exact(YQ _ _ _ _ E(M:mapped(dec_clock s)))|do 5 eexists;eauto].
Qed.
Lemma Ykcz neg price n(s:state 64 F)r t k:@Yci F YI(YF8 neg)price ->held neg s n ->let loop:=While(YXG neg) (YF8 neg)in evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->k<=YI loop+(YI loop+price)*n.
Proof.
intros Paid H loop E Ok W;refine(Ynt YI _ _(held neg)price _ n s r t H E Ok k W).
intros st m v out u I G Nz Clock Run Good;split;[intro h;exact(Paid(dec_clock st)out u h(proj1 I)Run Good)|].
destruct out as[out|].
- destruct out;try(destruct I as(_&a&b&c&d&w&_&_& ->);lia).
exfalso;apply(YEu(YF8 neg)ltac:(destruct neg;reflexivity)_ _ Run).
- exact(Ykcy neg st u m v I G Nz Run).
Qed.
 
Lemma Ykd0(s:state 64 F)w:Ya s c_key w ->eval s(YXG true)=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0)).
Proof.
intro C;cbn[YXG eval];unfold Ya in C;rewrite C;change(Some(ValWord(if word_lt w(n2w 0)then n2w 1 else n2w 0))=Some(ValWord(if 2^63<=?w2n w then n2w 1 else n2w 0:word 64))).
assert(L:word_lt w(n2w 0)=(2^63<=?w2n w)).
{ pose proof(WORD_LT w(n2w 0))as L;rewrite !word_msb_w2n in L;change(INT_MIN 64)with(2^63)in L;change(w2n(n2w 0:word 64))with 0 in L;change(2^63<=?0)with false in L.
destruct(2^63<=?w2n w),(word_lt w(n2w 0));try reflexivity;exfalso.
- assert(X:false=true)by(apply(proj2 L);right;split;[reflexivity|intro H;discriminate H]);discriminate X.
- destruct(proj1 L eq_refl)as[(_&H)|(H&_)];[lia|discriminate H]. }
rewrite L;destruct(2^63<=?w2n w);reflexivity.
Qed.
Lemma Ykd1 neg(s t:state 64 F):evaluate(YF8 neg,s)<>(Some panSem.Break,t).
Proof.
assert(Call0:forall dst f args(s0 t0:state 64 F),evaluate(panLang.Call(Some(dst,None))f args,s0)<>(Some panSem.Break,t0)).
{ intros dst f args s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct dst as[[k x]|];[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Set0:forall k x e(s0 t0:state 64 F),evaluate(Assign k x e,s0)<>(Some panSem.Break,t0)).
{ intros k x e s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s0 e);[destruct(is_valid_value _ _ _ _)|];discriminate E. }
assert(Seq0:forall p q,(forall s0 t0:state 64 F,evaluate(p,s0)<>(Some panSem.Break,t0)) ->(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(Seq p q,s0)<>(Some panSem.Break,t0)).
{ intros p q P Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p,s0))as[[r|]u]eqn:Ep;[injection E as ->_;exact(P _ _ Ep)|exact(Q _ _ E)]. }
assert(Dec0:forall x sh f args q,(forall s0 t0:state 64 F,evaluate(q,s0)<>(Some panSem.Break,t0)) ->forall s0 t0:state 64 F,evaluate(DecCall x sh f args q,s0)<>(Some panSem.Break,t0)).
{ intros x sh f args q Q s0 t0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|discriminate E].
destruct(clock s0=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(q,_))as[o z]eqn:Eq;injection E as ->_;exact(Q _ _ Eq). }
destruct neg;apply Dec0;repeat first[apply Seq0|apply Call0|apply Set0].
Qed.
 
Lemma Ykd2 neg:forall n(s t:state 64 F),held neg s n ->evaluate(While(YXG neg) (YF8 neg),s)=(None,t) ->exists m,m<=n/\held neg t m/\eval t(YXG neg)=Some(ValWord(n2w 0)).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t H E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s(YXG neg))as[[[w]|?|? ?]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
{ apply bool_decide_spec in Z;subst w;injection E as<-;exists n;split;[apply N.le_refl|split;assumption]. }
assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
destruct(clock s=?0);[discriminate E|].
destruct(evaluate(YF8 neg,dec_clock s))as[[r|]u]eqn:Run;[destruct r;try discriminate E|].
- exfalso;exact(Ykd1 neg _ _ Run).
- exfalso;exact(YEu(YF8 neg)ltac:(destruct neg;reflexivity)_ _ Run).
- destruct(Ykcy neg s u n w H G Nz Run)as(m&Lt&Hm);destruct(IH m Lt u t Hm E)as(m' &Le&Ht&Gt);exists m';split;[lia|split;assumption].
Qed.
Definition carry_rounds:N:=2*2^32+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yci F YI(YF8 true)p1 ->@Yci F YI(YF8 false)p2 ->@Yci F YI rest p3 ->mapped s ->Yir s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(YXG true) (YF8 true)in let L2:=While(YXG false) (YF8 false)in let q:=Seq L1(Seq L2 rest)in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->k<=2+(YI L1+(YI L1+p1)*carry_rounds)+(YI L2+(YI L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YI L1 s=Some j ->j<=YI L1+(YI L1+p1)*carry_rounds/\
(r1=None ->mapped u/\exists a' b' c' d' w',Yir u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<2^32)).
{ intros r1 u j E1 N1 W1;pose proof(Ykd0 s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=2^32)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y5d true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y5d true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y5d,carry_rounds,YaQB;destruct(_<? _);lia).
split;[pose proof(Ykcz true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(Ykd2 true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(Ykd0 u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y5d,debt in Le;change radix with(2^64)in Le;unfold YaQB in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite Ya7 in W1;cbn[work_layer]in W1;unfold Yam in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?Ya7 in W;destruct(YaL YI L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaL YI(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite Ya7 in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YI L2+(YI L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(Qv8.YHh L2 rest(YI L2+(YI L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y5d false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y5d false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y5d,carry_rounds,YaQC;destruct(_<? _);lia).
pose proof(Ykcz false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition Ykd3 es rest:prog 64:=Seq(Assign Local c_key(panLang.Shift ast.Asr(Var Local(strlit "col")) (panLang.Const(n2w 32))))
(Dec r_key Yg7(panLang.RStruct es) (Seq(While(YXG true) (YF8 true)) (Seq(While(YXG false) (YF8 false))rest))).
Definition Ykd4 es rest:=match Ykd3 es rest with Seq a d=>1+YI a+YI d|_=>0 end.
Definition loops_cost p1 p2 p3:=2+(YI(While(YXG true) (YF8 true))+(YI(While(YXG true) (YF8 true))+p1)*carry_rounds)
+(YI(While(YXG false) (YF8 false))+(YI(While(YXG false) (YF8 false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yci F YI(YF8 true)p1 ->@Yci F YI(YF8 false)p2 ->@Yci F YI rest p3 ->
@Yci F YI(Ykd3 es rest) (Ykd4 es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s r t k M E Nt W;unfold Ykd3 in E,W;set(q:=Seq(While(YXG true) (YF8 true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yg7(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YI A s=Some x/\x=YI A)by(destruct(YaL YI A s)as[x X];exists x;split;[exact X|];rewrite Ya7 in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite Ya7 in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaL YI D u)as[d Hd];assert(Kj:k=1+(YI A+d)).
{ pose proof Hd as Hd';rewrite Ya7 in Hd';rewrite X' in W;assert(Ww:Yji(YI(Seq A D)) (YoM(Some(YI A)) (work_layer YI(source_work YI)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YI D+loops_cost p1 p2 p3);[|change(Ykd4 es rest)with(1+YI A+YI D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ya7 in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply QjJ.paid_eq in Hd;change(YI(Dec r_key Yg7(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yg7=shape_of v))eqn:Sv;[|injection E as<- <-;apply QjJ.paid_eq in Hd;change(YI(Dec r_key Yg7(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(QhI.YHi v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,Qe3.quad a b c d0))u)with(set_var r_key(Qe3.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(Qe3.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaL YI q(set_var r_key(Qe3.quad a b c d0)u))as[h Hh].
assert(Kh:d=YI D+h)by(pose proof Hh as Hh';rewrite Ya7 in Hh';rewrite Hh' in Hd;apply QjJ.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(Ykcx w)o z h Eq Nt Hh).
- exact Mu.
- unfold Yir;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(Yji(YI(Seq A D)) (Some(YI A))=Some k)in W;change(Ykd4 es rest)with(1+YI A+YI D);assert(Kk:k=1+YI A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition Ykd5 d:prog 64:=let p:=Yi d in suffix_at(Nat.pred(YaWc p))p.
Definition Ykd6 d:list(exp 64):=match Ykd5 d with Seq _(Dec _ _(panLang.RStruct es)_)=>es|_=>[]end.
Definition Ykd7 d:prog 64:=match Ykd5 d with Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Lemma Ykd8:Ykd5 guestFn_p256_fp_mul=Ykd3(Ykd6 guestFn_p256_fp_mul) (Ykd7 guestFn_p256_fp_mul). Proof. reflexivity. Qed.
Lemma Ykd9:Ykd5 guestFn_p256_fp_sqr=Ykd3(Ykd6 guestFn_p256_fp_sqr) (Ykd7 guestFn_p256_fp_sqr). Proof. reflexivity. Qed.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWc(Yi d))) (Yi d),YdL c(YF8 true),YdL c(YF8 false),YdL c(Ykd7 d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(Ykd4(Ykd6 d) (Ykd7 d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Ydt F c ->Ykd5 d=Ykd3(Ykd6 d) (Ykd7 d) ->carry_quote c d=Some n ->@Yci F YI(Yi d)n.
Proof.
intros Env Sh;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(YdL c(YF8 true))as[p1|]eqn:Q1;[|discriminate];destruct(YdL c(YF8 false))as[p2|]eqn:Q2;[|discriminate];destruct(YdL c(Ykd7 d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
apply(@prefix_price_sound F c Env _ _ _ A);change(suffix_at(Nat.pred(YaWc(Yi d))) (Yi d))with(Ykd5 d);rewrite Sh.
exact(carry_tail_price _ _ p1 p2 p3(@Ye8 F c Env _ _ Q1) (@Ye8 F c Env _ _ Q2) (@Ye8 F c Env _ _ Q3)).
Qed.
End QdJy.
Module Qva.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB QhI Qoe Qa5K Q67 Qgt QjJ QGI QzD QdJq QdJp QdJt QdJu QdJx QdJy.
Open Scope N_scope.
 
Definition YkdA:N:=2121713847054.
Definition YkdB:N:=2121713846756.
Definition YkdC(o:option N) (k:N):bool:=match o with Some n=>n=?k|None=>false end.
Lemma YkdD:YkdC(carry_quote(YaW YaqD)guestFn_p256_fp_mul)YkdA=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkdE:YkdC(carry_quote(YaW YaqD)guestFn_p256_fp_sqr)YkdB=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkdF {F}:@Ydt F(YaW YaqD).
Proof. unfold YaqD;apply Qoe.YJn,Qa2m.YaW9. Qed.
Lemma YkdG F c d k:@Ydt F c ->Ykd5 d=Ykd3(Ykd6 d) (Ykd7 d) ->YkdC(carry_quote c d)k=true ->@Yci F YI(Yi d)k.
Proof.
intros E T Q;destruct(carry_quote c d)as[n|]eqn:C;[|discriminate Q];apply N.eqb_eq in Q;subst n;exact(carry_quote_sound F c d k E T C).
Qed.
Theorem YkdH F:@Yci F YI(Yi guestFn_p256_fp_mul)YkdA.
Proof. exact(YkdG F _ _ _ YkdF Ykd8 YkdD). Qed.
Theorem YkdI F:@Yci F YI(Yi guestFn_p256_fp_sqr)YkdB.
Proof. exact(YkdG F _ _ _ YkdF Ykd9 YkdE). Qed.
Definition fact(f:string) (n:N):mlstring*N:=(strlit f,n).
Definition YkdJ:list(mlstring*N):=[fact "keccak256" 3322741437784;fact "frame_open" 5856480364847;fact "u256_mod" 4380867042020;fact "u256_mulmod" 4380867062020;fact "u256_addmod" 4380867062020;fact "fn_mul" 4380867062120;fact "p256_fp_mul" 2121713847054;fact "p256_fp_sqr" 2121713846756;fact "pre_alt_bn128_pairing_check" 1464665194170740573;fact "pre_alt_bn128_add" 97357413;fact "pre_alt_bn128_mul" 237851970;fact "pre_modexp" 2270977039220978350;fact "pre_bls_g1_add" 325676997;fact "pre_bls_g1_msm" 27516779231976984;fact "pre_bls_g2_add" 326244772;fact "pre_bls_g2_msm" 44941879462507839;fact "pre_bls_pairing" 88251401443984480;fact "pre_bls_map_fp_to_g1" 349605277;fact "pre_bls_map_fp2_to_g2" 876196812;fact "pre_kzg_point_evaluation" 2797778455].
Lemma Ybpv:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
Section Facts.
Context {F:Type}.
Lemma named f p0 n:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit f))=Some p0 ->@Yci F YI p0 n ->@YN2 F(fact f n).
Proof. intros D B ps p sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
Lemma YkdK:@Yci F YI(Yi guestFn_keccak256)YkTu.
Proof. rewrite<-QzD.sharp_checked;exact(YkTt F). Qed.
Local Opaque YaW Yh evaluate.
Lemma open_value:@Yci F YI(Yi guestFn_frame_open)5856480364847.
Proof. exact(Yagy _ _ _ _ _ Ybpv(f_equal snd checked_constructor_prices)). Qed.
Lemma YkdL:@YN2 F(fact "keccak256" 3322741437784).
Proof. refine(named "keccak256" (Yi guestFn_keccak256)_ _ _);[vm_compute;reflexivity|exact YkdK]. Qed.
Lemma YkdM:@YN2 F(fact "frame_open" 5856480364847).
Proof. refine(named "frame_open" (Yi guestFn_frame_open)_ _ _);[vm_compute;reflexivity|exact open_value]. Qed.
Lemma YkdN:@YN2 F(fact "u256_mod" 4380867042020).
Proof. refine(named "u256_mod" (Yi guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(Ykcg F)]. Qed.
Lemma YkdO:@YN2 F(fact "u256_mulmod" 4380867062020).
Proof. refine(named "u256_mulmod" (Yi guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(Ykci F)]. Qed.
Lemma YkdP:@YN2 F(fact "u256_addmod" 4380867062020).
Proof. refine(named "u256_addmod" (Yi guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(Ykcj F)]. Qed.
Lemma YkdQ:@YN2 F(fact "fn_mul" 4380867062120).
Proof. refine(named "fn_mul" (Yi guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(Ykcl F)]. Qed.
Lemma YkdR:@YN2 F(fact "p256_fp_mul" 2121713847054).
Proof. refine(named "p256_fp_mul" (Yi guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|exact(YkdH F)]. Qed.
Lemma YkdS:@YN2 F(fact "p256_fp_sqr" 2121713846756).
Proof. refine(named "p256_fp_sqr" (Yi guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|exact(YkdI F)]. Qed.
Lemma YkdT:@YN2 F(fact "pre_alt_bn128_pairing_check" 1464665194170740573).
Proof. refine(named "pre_alt_bn128_pairing_check" (Yi guestFn_pre_alt_bn128_pairing_check)_ _ _);[vm_compute;reflexivity|exact Ykca]. Qed.
Lemma YkdU:@YN2 F(fact "pre_alt_bn128_add" 97357413).
Proof. refine(named "pre_alt_bn128_add" (Yi guestFn_pre_alt_bn128_add)_ _ _);[vm_compute;reflexivity|exact Ykbw]. Qed.
Lemma YkdV:@YN2 F(fact "pre_alt_bn128_mul" 237851970).
Proof. refine(named "pre_alt_bn128_mul" (Yi guestFn_pre_alt_bn128_mul)_ _ _);[vm_compute;reflexivity|exact Ykby]. Qed.
Lemma YkdW:@YN2 F(fact "pre_modexp" 2270977039220978350).
Proof. refine(named "pre_modexp" (Yi guestFn_pre_modexp)_ _ _);[vm_compute;reflexivity|exact Ykcv]. Qed.
Lemma YkdX:@YN2 F(fact "pre_bls_g1_add" 325676997).
Proof. refine(named "pre_bls_g1_add" (Yi guestFn_pre_bls_g1_add)_ _ _);[vm_compute;reflexivity|exact Ykc0]. Qed.
Lemma YkdY:@YN2 F(fact "pre_bls_g1_msm" 27516779231976984).
Proof. refine(named "pre_bls_g1_msm" (Yi guestFn_pre_bls_g1_msm)_ _ _);[vm_compute;reflexivity|exact Ykc2]. Qed.
Lemma YkdZ:@YN2 F(fact "pre_bls_g2_add" 326244772).
Proof. refine(named "pre_bls_g2_add" (Yi guestFn_pre_bls_g2_add)_ _ _);[vm_compute;reflexivity|exact Ykc4]. Qed.
Lemma Ykda:@YN2 F(fact "pre_bls_g2_msm" 44941879462507839).
Proof. refine(named "pre_bls_g2_msm" (Yi guestFn_pre_bls_g2_msm)_ _ _);[vm_compute;reflexivity|exact Ykc6]. Qed.
Lemma Ykdb:@YN2 F(fact "pre_bls_pairing" 88251401443984480).
Proof. refine(named "pre_bls_pairing" (Yi guestFn_pre_bls_pairing)_ _ _);[vm_compute;reflexivity|exact Ykc8]. Qed.
Lemma Ykdc:@YN2 F(fact "pre_bls_map_fp_to_g1" 349605277).
Proof. refine(named "pre_bls_map_fp_to_g1" (Yi guestFn_pre_bls_map_fp_to_g1)_ _ _);[vm_compute;reflexivity|exact YkcA]. Qed.
Lemma Ykdd:@YN2 F(fact "pre_bls_map_fp2_to_g2" 876196812).
Proof. refine(named "pre_bls_map_fp2_to_g2" (Yi guestFn_pre_bls_map_fp2_to_g2)_ _ _);[vm_compute;reflexivity|exact YkcC]. Qed.
Lemma Ykde:@YN2 F(fact "pre_kzg_point_evaluation" 2797778455).
Proof. refine(named "pre_kzg_point_evaluation" (Yi guestFn_pre_kzg_point_evaluation)_ _ _);[vm_compute;reflexivity|exact YkcE]. Qed.
Lemma Ykdf:List.Forall(@YN2 F)YkdJ.
Proof. exact(List.Forall_cons _ YkdL(List.Forall_cons _ YkdM(List.Forall_cons _ YkdN(List.Forall_cons _ YkdO(List.Forall_cons _ YkdP(List.Forall_cons _ YkdQ(List.Forall_cons _ YkdR(List.Forall_cons _ YkdS(List.Forall_cons _ YkdT(List.Forall_cons _ YkdU(List.Forall_cons _ YkdV(List.Forall_cons _ YkdW(List.Forall_cons _ YkdX(List.Forall_cons _ YkdY(List.Forall_cons _ YkdZ(List.Forall_cons _ Ykda(List.Forall_cons _ Ykdb(List.Forall_cons _ Ykdc(List.Forall_cons _ Ykdd(List.Forall_cons _ Ykde(List.Forall_nil _))))))))))))))))))))). Qed.
End Facts.
End Qva.
Module QrK.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva.
Open Scope N_scope.
 
Definition sharp_plan:list order:=[Do(Row 40 "bit_length64" [top]);Do(Row 10 "u256_bit_length" [top]);Do(Row 10 "max" [(0,256);(0,256)]);Do(Row 40 "u256_from_be" [top;(0,32)]);Do(Row 40 "is_zero_bytes" [top;(0,32)]);Do(Sink 300 "fp_reduce");Do(Sink 300 "fp_sqr");Do(Sink 300 "fp_mul");Do(Sink 300 "fp_add");Do(Sink 300 "fp_pow");Do(Sink 300 "fp_sqrt");Do(Sink 300 "fp_neg");Do(Sink 300 "secp256k1_decompress_r");Do(Sink 300 "mod_half");Do(Sink 300 "mod_sub");Do(Sink 300 "modinv_bin");Do(Sink 300 "fn_inv");Do(Sink 300 "fp_sub");Do(Sink 300 "ec_double");Do(Sink 300 "ec_add_affine");Do(Sink 300 "fp_inv");Do(Sink 300 "ec_to_affine");Do(Sink 300 "ec_mul2");Do(Sink 300 "secp256k1_recover");Do(Sink 300 "secp256k1_address_of_point");Do(Sink 300 "secp256k1_ecrecover");Do(Sink 300 "pre_ecrecover");Do(Sink 300 "blake2_g");Do(Sink 300 "blake2b_f");Do(Row 40 "blake2b_f" [(0,2^32-1);top;top;top;top;top]);Do(Sink 300 "pre_blake2f");Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify");Do(Sink 300 "pre_p256verify");Do(Sink 300 "pre_sha256");Do(Sink 300 "pre_ripemd160");Do(Sink 300 "pre_identity");Do(Sink 300 "op_addmod");Do(Sink 300 "op_mulmod");Do(Sink 300 "u256_exp");Do(Sink 300 "op_exp");Do(Sink 300 "u256_from_be");Do(Sink 300 "op_keccak");Do(Sink 300 "address_to_u256");Do(Sink 300 "op_address");Do(Sink 300 "ws_account_leaf");Do(Sink 300 "rlp_read_length");Do(Sink 300 "_rlp_validate_items_body");Do(Sink 300 "rlp_validate_items");Do(Sink 300 "rlp_item_total");Do(Sink 300 "decode_account_from_leaf");Do(Sink 300 "ws_get_account_optional");Do(Sink 300 "get_pre_state_account_optional");Do(Sink 300 "get_account_optional");Do(Sink 300 "get_account");Do(Sink 300 "op_balance");Do(Sink 300 "op_origin");Do(Sink 300 "op_caller");Do(Sink 300 "op_calldataload");Do(Sink 300 "ext_code_of");Do(Sink 300 "op_extcodesize");Do(Sink 300 "op_extcodecopy");Do(Sink 300 "op_extcodehash");Do(Sink 300 "op_blockhash");Do(Sink 300 "op_coinbase");Do(Sink 300 "op_prevrandao");Do(Sink 300 "op_selfbalance");Do(Sink 300 "op_blobhash");Do(Sink 300 "calculate_blob_gas_price");Do(Sink 300 "op_blobbasefee");Do(Sink 300 "op_mload");Do(Sink 300 "ws_storage_root_of");Do(Sink 300 "set_storage");Do(Sink 300 "op_push");Do(Row 12 "rlp_be_len" [top]);Do(Row 12 "rlp_put_be" [top;top;(0,0)]);Do(Row 12 "rlp_put_be" [top;top;(1,1)]);Do(Row 12 "rlp_put_be" [top;top;(2,2)]);Do(Row 12 "rlp_put_be" [top;top;(3,3)]);Do(Row 12 "rlp_put_be" [top;top;(4,4)]);Do(Row 12 "rlp_put_be" [top;top;(5,5)]);Do(Row 12 "rlp_put_be" [top;top;(6,6)]);Do(Row 12 "rlp_put_be" [top;top;(7,7)]);Do(Row 12 "rlp_put_be" [top;top;(8,8)]);Merge "rlp_put_be" [top;top]0 8[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8)];Do(Sink 300 "rlp_write_header");Do(Sink 300 "rlp_encode_bytes");Do(Row 40 "rlp_encode_bytes" [top;top;(20,20)]);Do(Sink 300 "rlp_encode_word");Do(Sink 300 "rlp_encode_list_header");Do(Sink 300 "compute_contract_address");Do(Sink 300 "is_account_alive");Do(Sink 300 "ws_account_has_storage");Do(Sink 300 "account_has_storage");Do(Sink 300 "account_deployable");Do(Sink 300 "is_zero_bytes");Do(Sink 300 "precompile_index");Do(Sink 300 "calculate_delegation_cost");Do(Sink 300 "compute_create2_contract_address");Do(Row 40 "op_push" [(0,32)]);Do(Row 20 "op_log" [(0,4)])].
Definition Ykdg:list string:=[
"keccak256";"frame_open";"u256_mod";"u256_mulmod";"u256_addmod";"fn_mul";"p256_fp_mul";"p256_fp_sqr";"pre_alt_bn128_pairing_check";"pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_modexp";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_kzg_point_evaluation";"fp_reduce";"fp_sqr";"fp_mul";"fp_add";"fp_pow";"fp_sqrt";"fp_neg";"secp256k1_decompress_r";"mod_half";"mod_sub";"modinv_bin";"fn_inv";"fp_sub";"ec_double";"ec_add_affine";"fp_inv";"ec_to_affine";"ec_mul2";"secp256k1_recover";"secp256k1_address_of_point";"secp256k1_ecrecover";"pre_ecrecover";"blake2_g";"blake2b_f";"pre_blake2f";"p256_fp_reduce";"p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_ec_double";"p256_ec_add_affine";"p256_ec_mul2";"p256_verify";"pre_p256verify";"pre_sha256";"pre_ripemd160";"pre_identity";"op_addmod";"op_mulmod";"u256_exp";"op_exp";"u256_from_be";"op_keccak";"address_to_u256";"op_address";"ws_account_leaf";"rlp_read_length";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"op_balance";"op_origin";"op_caller";"op_calldataload";"ext_code_of";"op_extcodesize";"op_extcodecopy";"op_extcodehash";"op_blockhash";"op_coinbase";"op_prevrandao";"op_selfbalance";"op_blobhash";"calculate_blob_gas_price";"op_blobbasefee";"op_mload";"ws_storage_root_of";"set_storage";"op_push";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"is_account_alive";"ws_account_has_storage";"account_has_storage";"account_deployable";"is_zero_bytes";"precompile_index";"calculate_delegation_cost";"compute_create2_contract_address"].
Definition planned:state2:=List.fold_left(Ykbp trial_text)sharp_plan(Ykav YkdJ,[]).
Definition Ykdh:list N:=Eval vm_compute in List.map(fun f=>match YaW(fst planned) (strlit f)with Some n=>n|None=>0 end)Ykdg.
Definition Ykdi:list(mlstring*N):=List.combine(List.map strlit Ykdg)Ykdh.
Definition sharp_rows:list row:=Eval vm_compute in snd planned.
Definition Ykdj(m:mlstring ->option N) (a:mlstring*N):bool:=match m(fst a)with Some n=>n=?snd a|None=>false end.
Definition kept(m:mlstring ->option N) (R:list row) (P:list(mlstring*N)) (T:list row):bool:=andb(List.forallb(Ykdj m)P) (list_eqb Ykb4 R T).
Lemma Ykdk:kept(YaW(fst planned)) (snd planned)Ykdi sharp_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ykdl F r P T:good F r ->kept(YaW(fst r)) (snd r)P T=true ->List.Forall(@YN2 F)P/\List.Forall(row_fine F)T.
Proof.
intros[Env All]K;apply andb_true_iff in K as[A B];apply(Ykb6 _ row_same)in B;subst T;split;[|exact All].
apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)A a Ia)as C;unfold Ykdj in C.
destruct(YaW(fst r) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Local Opaque sharp_plan Ykav.
Lemma Ykdm F:good F planned.
Proof. unfold planned;apply(Ykbr F _ _ _(trial_text_ok F));split;[exact(Ykax _ Ykdf)|exact(List.Forall_nil _)]. Qed.
Theorem Ykdn F:List.Forall(@YN2 F)Ykdi.
Proof. exact(proj1(Ykdl F _ _ _(Ykdm F)Ykdk)). Qed.
Theorem YVO F:List.Forall(row_fine F)sharp_rows.
Proof. exact(proj2(Ykdl F _ _ _(Ykdm F)Ykdk)). Qed.
End QrK.
Module Qwp.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK QcL.
Open Scope N_scope.
 
Definition YsM:Yos:=Ykav Ykdi.
Definition Ykdo(m:mlstring ->option N)f n:bool:=match m(strlit f)with Some k=>k=?n|None=>false end.
Lemma YMM {F}:@Ydt F(YaW YsM).
Proof. exact(Ykax _(Ykdn F)). Qed.
Lemma Ykdp {F} m f p n:@Ydt F(YaW m) ->option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit f))=Some p ->Ykdo(YaW m)f n=true ->@Yci F YI p n.
Proof.
intros E D Q;unfold Ykdo in Q;destruct(YaW m(strlit f))as[k|]eqn:L;[|discriminate Q];apply N.eqb_eq in Q;subst k.
destruct(FLOOKUP Yh(strlit f))as[[ps[b sh]]|]eqn:T;[|discriminate D];injection D as<-;exact(E _ _ _ _ _ T L).
Qed.
Definition Ykdq:N:=8762041851617.
Lemma recover_checked:Ykdo(YaW YsM) "secp256k1_recover" Ykdq=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
End Qwp.
Module QEQ.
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
Import Qbb Qy2 Qaw QU QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk.
Import QcL Qat QaE Qpn QcS QbM QmB QJ QQ Qbk QCS Qil Qm9 FrameIterationWork QcW QaJ Qgd QN QT Qa1 QfN Quh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Ykdr {A} (a b:A):Some a=Some b ->a=b.
Proof. congruence. Qed.
Definition Ykds(table:mlstring->option N) (v:N):option N:=match YfU(n2w v:word 64)dispatcher with|Some(c,Some p)=>Yji c(YdL table p)
|Some(c,None)=>Some c|None=>None end.
Definition Ykdt:list N:=Eval vm_compute in List.map N.of_nat(List.seq 0 256).
Definition listed(skip:list N)v:=List.existsb(N.eqb v)skip.
Fixpoint most_leaf table skip(vs:list N):option N:=match vs with| []=>Some 0|v::rest=>if listed skip v then most_leaf table skip rest else YzA N.max(Ykds table v) (most_leaf table skip rest)end.
Definition round_quote table skip:=YzA N.max(Yji 31(YdL table Ybu)) (Yji 139(most_leaf table skip Ykdt)).
Lemma Ykdu(b:word 8):List.In(w2n b)Ykdt.
Proof.
pose proof(w2n_lt b)as L;change(dimword 8)with 256 in L.
change Ykdt with(List.map N.of_nat(List.seq 0 256));apply List.in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply List.in_seq;lia.
Qed.
 
Definition Yzk {F} (s t:state 64 F) (b:word 8)j:Prop:=exists pc,eval s(Ya9(strlit "ev")0)=Some pc/\eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
source_work YI dispatcher(YaZ(Ybk(Ya0 s)pc) (w2w b))=Some j.
 
Lemma Ykdv {F} f body(s z:state 64 F)r j:mapped s ->FLOOKUP Yh f=Some([],(body,One)) ->evaluate(Ykj f,s)=(r,z) ->r<>Some TimeOut ->source_work YI(Ykj f)s=Some j ->exists r' u h,evaluate(body,set_locals FEMPTY(dec_clock s))=(r',u) /\r'<>Some TimeOut/\
source_work YI body(set_locals FEMPTY(dec_clock s))=Some h/\j<=4+h.
Proof.
intros M Fn E Nt W;unfold Ykj in E,W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W;cbn[extra.OPT_MMAP]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E,W;cbn[evaluate_body extra.OPT_MMAP]in E,W.
rewrite(proj1 M),(Yxg _ _ Fn)in E,W.
destruct(clock s=?0)eqn:C in E,W;[injection E as<- _;contradiction|].
rewrite !fix_clock_evaluate in E,W.
destruct(evaluate(body,set_locals FEMPTY(dec_clock s)))as[r' u]eqn:B.
destruct(YaL YI body(set_locals FEMPTY(dec_clock s)))as(h&H).
exists r',u,h;split;[reflexivity|split;[intros ->;injection E as<- _;contradiction|split;[exact H|]]].
rewrite H in W.
assert(Ret:YI(panLang.Return(Const(n2w 0)):prog 64)<=2)by(vm_compute;discriminate).
destruct r' as[[| | | |v|tag ex|evt]|];try destruct(negb _);cbn beta iota in W;first[assert(1+(1+(h+0))=j)by exact(Ykdr _ _ W);lia|assert(1+((1+(h+0))+(YI(panLang.Return(Const(n2w 0)):prog 64)+0))=j)by exact(Ykdr _ _ W);lia].
Qed.
End QEQ.
Module QpX.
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
Import Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ QbM QcB.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QcL QAG Qq4 Qek Qel Qke.
Open Scope N_scope.
 
Definition Ykdw:list mlstring:=List.map strlit[
"op_blobbasefee";"destroy_account";"modify_state_commit";"increment_nonce";"move_ether";"set_code";"create_finish";"run_precompile";"frame_prologue";"frame_start";"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_create2";"op_staticcall";"op_selfdestruct";"incorporate_child_on_success";"rollback_child_access";"op_dispatch";"finish_child";"frame_epilogue"].
Definition dispatch_name:mlstring:=strlit "op_dispatch".
Definition Ykdx:list rng:=[(0,83);(84,84);(85,85);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition Ykdy(P:list(mlstring*N))f:=List.existsb(fun a=>YgP f(fst a))P.
Definition YgN:=all_loops trial_text YsM sharp_rows 40.
Definition Ykdz(P:list(mlstring*N)) (w:Yos)f:Yos:=if Ykdy P f then w else if YgP f dispatch_name then
match split_price(known w sharp_rows)YgN 40(strlit "op") (Yi guestFn_op_dispatch)Ykdx with Some n=>w|+ (f,n)|None=>w end
else Ykbi YgN sharp_rows 40 w f.
Definition YOJ(P:list(mlstring*N)):Yos:=List.fold_left(fun m a=>m|+ (fst a,snd a))P YsM.
Definition Yc7 P:Yos:=List.fold_left(Ykdz P)Ykdw(YOJ P).
Definition round_price P:option N:=YdL(YaW(Yc7 P))YU.
Definition YbU {F} root(start:state 64 F) (a:mlstring*N):Prop:=forall ps p sh,FLOOKUP Yh(fst a)=Some(ps,(p,sh)) ->Yb2 root start p(snd a).
Lemma Yke0:covers 0 Ykdx=true. Proof. reflexivity. Qed.
Lemma Yke1:FLOOKUP Yh dispatch_name=Some([(strlit "op",One)],(Yi guestFn_op_dispatch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yke2 a b:YgP a b=true ->a=b.
Proof. intro H;destruct(Yey a b)as[E|E];[exact E|discriminate H]. Qed.
Lemma put_given {F} root(start:state 64 F)m a:YiD root start(YaW m) ->YbU root start a ->YiD root start(YaW(m|+ (fst a,snd a))).
Proof.
intros E G f ps p sh n D Q;unfold YaW in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[<-|Dif];[injection Q as<-;exact(G _ _ _ D)|exact(E _ _ _ _ _ D Q)].
Qed.
Definition insideb(a:rng)n:bool:=andb(fst a<=?n) (n<=?snd a).
Lemma Yke3 a n:insideb a n=true ->inside a n.
Proof. intro H;apply andb_true_iff in H as[A B];apply N.leb_le in A;apply N.leb_le in B;apply inside_of;split;assumption. Qed.
Local Opaque evaluate Yh source_work YaW Ykdi sharp_rows Ykav.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Yke4:Ykbf YgN F.
Proof. exact(all_loops_ok F _ 40 _ _(trial_text_ok F)YMM(YVO F)). Qed.
Lemma Y1u P:List.Forall(YbU root start)P ->YiD root start(YaW(YOJ P)).
Proof.
unfold YOJ;assert(E:YiD root start(YaW YsM))by(intros f ps p sh n D Q;apply Ye1;exact(YMM _ _ _ _ _ D Q)).
revert E;generalize YsM as m;induction P as[|a r IH];intros m E G;[exact E|inversion G as[|? ? Ga Gr];subst;cbn[List.fold_left]].
exact(IH _(put_given root start m a E Ga)Gr).
Qed.
Lemma Yke5 P w f:YiD root start(YaW w) ->YiD root start(YaW(Ykdz P w f)).
Proof.
intro E;unfold Ykdz;destruct(Ykdy P f);[exact E|];destruct(YgP f dispatch_name)eqn:N0.
- apply Yke2 in N0;subst f;destruct(split_price _ _ _ _ _ _)as[n|]eqn:Q;[|exact E].
refine(Y8p root start w _ _ _ _ n E Yke1 _).
exact(split_body root start YsM YgN YMM Yke4 sharp_rows w 40 _ _ _ n(YVO F)E Yke0 Q).
- exact(Ykbk root start YsM YgN YMM Yke4 sharp_rows 40 w f(YVO F)E).
Qed.
Theorem YOl P:List.Forall(YbU root start)P ->YiD root start(YaW(Yc7 P)).
Proof.
intro G;unfold Yc7;apply(Ykbj(Ykdz P) (fun w=>YiD root start(YaW w)) (fun w f=>Yke5 P w f)).
exact(Y1u P G).
Qed.
Theorem Yke6 P n:List.Forall(YbU root start)P ->round_price P=Some n ->Yb2 root start YU n.
Proof. intros G Q;exact(YN6 root start _ _(YOl P G)_ _(YTu _)Q). Qed.
 
Definition split_quote P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdt then
match YdL(YaW(Yc7 P))Ybu,split_price(known(Yc7 P)sharp_rows)YgN 40(strlit "op")dispatcher rs with|Some f,Some m=>Some(N.max(31+f) (139+m))|_,_=>None end else None.
Definition Yke7 P skip(rs:list rng):option N:=if List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)rs))Ykdt then
option_map(N.add 139) (split_price(known(Yc7 P)sharp_rows)YgN 40(strlit "op")dispatcher rs)else None.
 
 
End Round.
 
Definition Yke8(P:list(mlstring*N)):Prop:=covered_starts(fun _ _ s0 k=>List.Forall(YbU QG.entry_call(set_clock k s0))P).
Theorem covered_table P:Yke8 P ->covered_starts(fun _ _ s0 k=>YiD QG.entry_call(set_clock k s0) (YaW(Yc7 P))).
Proof. exact(YbT _ _(fun _ _ s0 k G=>YOl QG.entry_call(set_clock k s0)P G)). Qed.
End QpX.
Module QdJz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa4 Qbf QcX QuW QaN Qbp QJ Qam Qa5k Qa5l Qh0 Qak QU QN QT QbR QQ QbM QcB Qat QaE QcS.
Open Scope N_scope.
Definition Y2O:=Yi guestFn_set_delegation.
Definition Yke9:=panLang.Load One(increment(strlit "te") (n2w 152)).
Definition YkeA:prog 64:=Seq YOs(panLang.Return(Const(n2w 0))).
Definition YkeB:=Dec(strlit "n")One Yke9(Dec(strlit "i")One(Const(n2w 0))YkeA).
Definition YkeC:=before_mark(YaeN "n")Y2O.
Definition prefix_cap:=39813036929749800234788689338144580399483.
Example prefix_price:YdL(YaW YauM)YkeC=Some prefix_cap.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Y2O YEl YOs evaluate source_work YaW YauM.
End QdJz.
Module QdK0.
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
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf QcS.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb.
Local Opaque YEl YOs evaluate source_work YauM YaW.
Definition count_reads {F} root(start:state 64 F)n:=forall site count,reached root start YkeB site ->eval site Yke9=Some(ValWord count) ->w2n count<=n.
Definition no_loop(_:exp 64) (_:prog 64):option N:=None.
End QdK0.
Module QWm.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QcL.
Open Scope N_scope.
 
Definition YkeD:list order:=[Do(Row 40 "u256_byte_length" [top]);Do(Sink 300 "u256_to_be_min");Do(Sink 300 "rlp_put_u256");Do(Sink 300 "recover_authority");Do(Sink 300 "get_code");Do(Sink 300 "get_pre_state_account");Do(Sink 300 "is_valid_delegation");Do(Sink 300 "validate_authorization_checks");Do(Sink 300 "account_exists")].
Definition YkeE:list string:=["u256_to_be_min";"rlp_put_u256";"recover_authority";"get_code";"get_pre_state_account";"is_valid_delegation";"validate_authorization_checks";"account_exists"].
Definition signed:state2:=List.fold_left(Ykbp trial_text)YkeD(YsM,sharp_rows).
Definition YkeF:list N:=Eval vm_compute in List.map(fun f=>match YaW(fst signed) (strlit f)with Some n=>n|None=>0 end)YkeE.
Definition YkeG:list(mlstring*N):=List.combine(List.map strlit YkeE)YkeF.
Lemma YkeH:List.forallb(Ykdj(YaW(fst signed)))YkeG=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YkeD YsM sharp_rows.
Lemma YkeI F:good F signed.
Proof. unfold signed;apply(Ykbr F _ _ _(trial_text_ok F));split;[exact YMM|exact(YVO F)]. Qed.
Theorem YkeJ F:List.Forall(@YN2 F)YkeG.
Proof.
pose proof(proj1(YkeI F))as Env;apply List.Forall_forall;intros a Ia;pose proof(proj1(List.forallb_forall _ _)YkeH a Ia)as C;unfold Ykdj in C.
destruct(YaW(fst signed) (fst a))as[n|]eqn:Q;[|discriminate C];apply N.eqb_eq in C;subst n.
intros ps p sh D;exact(Env _ _ _ _ _ D Q).
Qed.
Definition YkeK:Yos:=List.fold_left(fun m a=>m|+ (fst a,snd a))YkeG YsM.
Local Opaque YaW.
Theorem YkeL F:@Ydt F(YaW YkeK).
Proof.
unfold YkeK;pose proof(@YMM F)as E;revert E;generalize YsM as m;generalize(YkeJ F);generalize YkeG as l.
induction l as[|a l IH];intros G m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);destruct a as[f n];exact(YIV _ _ _ E Ga).
Qed.
 
End QWm.
Module QJN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Import SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QV0 QbR Qat QaE Q5N QT Qsw.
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
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf QcS.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke.
Import list.
Import finite_map.
Import SourceSemantics.
 
Local Opaque evaluate source_work.
Local Lemma signed_auth_guard {F} (s:state 64 F)i n w:Ya s(strlit "i")i ->Ya s(strlit "n")n ->eval s(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")))=Some(ValWord w) ->w<>n2w 0 ->Yfa i<Yfa n.
Proof.
intros I N;cbn[eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs i)(Zs n));intros[= <-]NZ;[pose proof(signed_index_Z i);pose proof(signed_index_Z n);lia|contradiction].
Qed.
 
Definition counted_price item n:=5+2+1+4+(4+item)*N.min n(Qh0.Yjt 120)+2.
Local Opaque YEl YOs evaluate source_work YauM YaW.
Definition item_mark item n(p:prog 64):=if YaeN "n" p then Some(counted_price item n)else None.
 
Definition YkeM(m:Yos):Yos:=List.fold_left(fun m a=>m|+ (fst a,snd a))YkeG m.
Definition YkeN P:=YkeM(Yc7 P).
Definition YkeO P:option N:=match cost(known(YkeN P)sharp_rows)YgN 40 YEl[]with Some o=>Some(rc o)|None=>None end.
Definition YkeP P n:option N:=match YkeO P with None=>None|Some item=>region_quote(item_mark item n)no_loop(YaW(YkeN P))Y2O end.
Local Opaque YsM sharp_rows YgN Yh.
Lemma YkeQ {F} root(start:state 64 F)m:YiD root start(YaW m) ->YiD root start(YaW(YkeM m)).
Proof.
unfold YkeM;generalize(YkeJ F);generalize YkeG as l;intros l G;revert m;induction l as[|a l IH];intros m E;[exact E|inversion G as[|? ? Ga Gl];subst;cbn[List.fold_left]].
apply(IH Gl);refine(put_given root start m a E _);intros ps p sh D;apply Ye1;exact(Ga ps p sh D).
Qed.
 
End QJN.
Module QxQ.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Theorem decoder_capped:Yjx decoder_body capped_decoder_price.
Proof.
refine(YbT _ _ _ YcZ);intros input ctxt s0 k(_&_&_&_&_&_&_&_&_&W).
exact(reached_decoder _ _ W).
Qed.
Theorem YkeR:Yjx(Yi guestFn_mpt_from_witness)YUT.
Proof. refine(YkSq _ _ _ _ _ decoder_capped);intros start D;exact(YkaQ _ start _ _ capped_from_checked D). Qed.
Definition YkeS d:=YdL(YkaM d) (Yi guestFn_state_init).
Theorem YkeT {F} root(start:state 64 F)d n:YkeS d=Some n ->Yb2 root start(Yi guestFn_decode_witness_to_mpt)d ->Yb2 root start(Yi guestFn_state_init)n.
Proof. intros Q D;exact(YN6 root start _ _(YkaP root start d D)_ _(YTu _)Q). Qed.
Definition capped_state_init:N:=8612008928130364018811.
Example capped_init_checked:YkeS capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YkSq _ _ _ _ _ decoder_capped);intros start D;exact(YkeT _ start _ _ capped_init_checked D). Qed.
End QxQ.
Module QdK1.
Import QarI QOf QAP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Open Scope N_scope.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai Qaa QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q9I Qjv QrW Qet Qb2.
Local Opaque Yc9j baselineSubmission YV2.
Import Qw7 Qrk QAF QMR Qju Qagy.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qap QaF QaK QJ Qaf Qaa Qba Qcg Qa1 QbE Qcv Qbz Qiq QkA Qai QbG QaM QDn Qrk QgC Qxc Qlp QoN.
Open Scope N_scope.
Open Scope N_scope.
Import Qba Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QJ Qaa QoN Qlp QcIG Qv5 Qct Qek QHj Qel Qr5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab QaMw QaZ QgQ Q42 QaaR QaaS QaaT QYh Qby QaP.
Import QY Qae Qak QcS QpU Qmf QeP QcJ Qap Qa0 QaJv QaJt Qr5 QaAl QQ6 Qab1 Qcp QeQ Qabm Qabl Qkt Qas Qbh Qfh Qa2z Qos Qac Qabn QCw QaI Qaq Qa3 QZ Qdi Qdc QCL Qab2 QaMx QaJa QAJ Qacy QdDX Qad QaH Qau QaE Qat Qke.
Open Scope N_scope.
 
Theorem YkeU:covered_starts(fun _ _ s0 k=>Yd7Z(set_clock k s0)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS YkOE)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;cbv beta.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
destruct(YdzC input ctxt s0 k D Sites Writers)as(Setters&Pools).
assert(P:YdRn(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ).
}
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[U0 P0].
destruct(YcCs QG.entry_call start 0 1 ltac:(lia)U0 P0)as(U1&P1).
assert(Frame:forall fin child,reached QG.entry_call start Qcv.finish_body fin ->QaF.YF fin child ->Qap.YH child).
{ intros fin child At Ev;destruct(YgOs input ctxt s0 k 0 fin D Zero Records U1 P1 At(N.le_0_l _))as(actual&rec&E&_&Fr&_).
unfold QaF.YF in Ev,E;rewrite Ev in E;injection E as<-;exact Fr.
}
pose proof(YgOu input ctxt s0 k D Sites Frame(fun fin At=>Yhte input ctxt s0 k 0 fin D Records U1 P1 At(N.le_0_l _))Zero)as Rollback.
exact Rollback.
Qed.
Lemma YkeV {F}(s:state 64 F)hp r:YaP s hp r ->w2n(Yaa(memory s)(Yx r)24)<=2^27.
Proof.
intros((_&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_) &_).
destruct Layout as((A1&A2&A3) &_&_&Pc&_&_&_&_&_& (_&Cell) &_).
assert(E:Yaa(memory s)(Yx r)24=pos)by(unfold Yaa,Yj in*;rewrite Cell;reflexivity).
rewrite E;change(w2n Yz)with 2965299200 in A3||(let v:=eval vm_compute in(w2n Yz)in change(w2n Yz)with v in A3).
change(2^27)with 134217728;lia.
Qed.
Definition YkeW:N:=2^48.
Definition cut_rows_price size:=match Yd7T size(2^27)with Some n=>n|None=>0 end.
Lemma YkeX:(Yd7T 20(2^27)=Some(cut_rows_price 20) /\cut_rows_price 20<=YkeW) /\
Yd7T 52(2^27)=Some(cut_rows_price 52) /\cut_rows_price 52<=YkeW.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YkeY size a b x y:a<=b ->Yd7T size a=Some x ->Yd7T size b=Some y ->x<=y.
Proof.
intros L;unfold Yd7T;destruct(YaZy _ _)as[p|];[|intro E;discriminate E].
intros E1 E2;change(Some(15+(7+(27+p))*a)=Some x)in E1;change(Some(15+(7+(27+p))*b)=Some y)in E2.
assert(X:x=15+(7+(27+p))*a)by congruence;assert(Y:y=15+(7+(27+p))*b)by congruence;rewrite X,Y.
apply(proj1(N.add_le_mono_l _ _ _));apply N.mul_le_mono_l;exact L.
Qed.
Lemma YkeZ {F}(s:state 64 F)hp r saved:mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "n")saved ->YaP s hp r ->Yau r=20 \/Yau r=52 ->QcT.YbM s(Yi guestFn_htab_truncate)YkeW.
Proof.
intros M T N Row Size.
assert(Fit:Yau r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(Yaa(memory s)(Yx r)24)-w2n saved).
assert(L:d<=2^27)by(pose proof(YkeV s hp r Row);unfold d;lia).
destruct YkeX as((Q1&B1) &Q2&B2).
assert(Q:exists bound,Yd7T(Yau r)d=Some bound/\bound<=YkeW).
{ destruct Size as[-> | ->].
- destruct(Yd7T 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeY _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold Yd7T in X,Q1;destruct(YaZy _ _);discriminate.
- destruct(Yd7T 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(YkeY _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold Yd7T in X,Q2;destruct(YaZy _ _);discriminate. }
destruct Q as(bound&Q&Le);intros x t k E Ok W.
pose proof(Yd7U s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem Ykea {F}(start:state 64 F):mapped start ->Yd7Z start ->Yb2 QG.entry_call start(Yi guestFn_htab_truncate)YkeW.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(YcPF start en(proj1 Map)At)as(caller&child&ti&ni&Prefix&Here&Ch&_&_&Mem&T&N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(Yk17 _ _ _ _ At)as(Da&Be);destruct(Yk17 _ _ _ _ Here)as(Da1&Be1).
assert(R:exists hp r,Yx r=Yaa(memory caller)child ti/\YaP caller hp r/\(Yau r=20 \/Yau r=52)).
{ destruct Prefix as[(-> & -> &Site)|(-> & -> &s&Site&A)].
- destruct(Rows caller child Site Ch)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
exists hp,account;auto.
- assert(C:Ya s(strlit "child")child)by(unfold Ya in*;rewrite(YhL _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp&account&storage&Outside&Ac&St&A20&S52&AR&SR&Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(YaL YI(YVY 168 264)s)as(j&J).
destruct(Yd7Y s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(Yd7F s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:Yaa(memory caller)child 176=Yaa(memory s)child 176)by(unfold Yaa;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp&r&Addr&Row&Size).
refine(YkeZ en hp r(Yaa(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(YhF caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem Ykeb:Yjx(Yi guestFn_htab_truncate)YkeW.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YkeU)).
intros input ctxt s0 k(D&Rows);unfold start_setup in D;refine(Ykea _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
Qed.
End QdK1.
Module QdK2.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM QxQ QdJk.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
 
End QdK2.
Module QXG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YkZJ YkZ4 Y6J Ytg Yai YhS.
 
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem Ykec m t:Y6J m YkZJ=Some t ->Yjx message_body m ->Yjx Yai t.
Proof.
intros Q Msg;refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _(YkZd YcZ Yfy)Msg)))).
intros input ctxt s0 k(D&Facts&Count&Message)sys r u0 j Root Ms Run Good Work.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
refine(Ybrt Yai sys m YkZJ t Q _ _ sys r u0 j(reached_root _ _)Ms Run Good Work).
- intros u ru tu ju At;exact(Message u ru tu ju(Yn _ _ _ _ _ _ Root At)).
- intros u ru tu ju At Mu;exact(YkZP Yai sys(Count sys Root)u ru tu ju(conj At(YkZ8(set_clock k s0)u 0 M B U P(Yn _ _ _ _ _ _ Root At) (N.le_0_l _)))Mu).
Qed.
Theorem Yked p m t:Y6J m YkZJ=Some t ->Yjx message_body m ->YJJ p ->YJJ(YkZA p m YkZ4 t).
Proof.
intros Q Msg H;pose proof(YkZB YcZ)as I;unfold YkZA.
apply YC5;[|exact(YkSy _ I)].
apply YC5;[|exact(YkSx _ _ Msg I)].
apply YC5;[|exact(YkSw _ _ Msg I)].
apply YC5;[exact H|exact(YkSu _(Ykec m t Q Msg))].
Qed.
End Facts.
End QXG.
Module QQ0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf.
Import Qjc Qa8 Qw7 FrameIterationWork Qtu QcB QgS QHp QaK QuD.
Import QXG Qe4 Qim.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Section Facts.
Hypothesis Yfy:covered_starts YEa.
Theorem Ykee:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall h,reached QG.entry_call start YkSp h ->mapped h ->exists n,YeP h n/\n<=YC4).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&_);cbv zeta;intros h At _.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Late) &_).
destruct(Late(N.le_0_l _))as(_&_&_&_&Grants&_).
destruct(Yj1E input ctxt s0 k(0+1)D Grants U1 P1 h ltac:(lia)At)as(n&Pot&Max).
exists n;split;[apply YYA;exists 1%nat;exact Pot|exact Max].
Qed.
End Facts.
Theorem Ykef:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall h,reached QG.entry_call start YkSp h ->mapped h ->exists n,YeP h n/\n<=YC4).
Proof. exact(Ykee Yfy). Qed.
 
Theorem Ykeg row:Yjx YU row ->Yjx YkSp(YkSi row YC4).
Proof. exact(YkT2 YcZ row YC4 Ykef). Qed.
Theorem Ykeh row m:YaW(Ybqc(YkSi row YC4))(strlit "process_message_call")=Some m ->Yjx YU row ->Yjx message_body m.
Proof. intros Q R;exact(YkSz _ _ Q(Ykeg row R)). Qed.
 
Theorem Ykei row m t p:YaW(Ybqc(YkSi row YC4))(strlit "process_message_call")=Some m ->Y6J m YkZJ=Some t ->Yjx YU row ->YJJ p ->YJJ(YkZA p m YkZ4 t).
Proof. intros Q T R;exact(Yked YcZ Yfy p m t T(Ykeh row m Q R)). Qed.
 
Definition Ykej:=Eval vm_compute in match YaW(Ybqc(YkSi Ybqq YC4))(strlit "process_message_call")with Some m=>m|None=>0 end.
Definition Ykek:=Eval vm_compute in match Y6J Ykej YkZJ with Some t=>t|None=>0 end.
Lemma Ykel:YaW(Ybqc(YkSi Ybqq YC4))(strlit "process_message_call")=Some Ykej.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykem:Y6J Ykej YkZJ=Some Ykek.
Proof. vm_compute;reflexivity. Qed.
Theorem Yken:Yjx message_body Ykej.
Proof. exact(Ykeh _ _ Ykel(YkT5 YcZ)). Qed.
Theorem Ykeo p:YJJ p ->YJJ(YkZA p Ykej YkZ4 Ykek).
Proof. exact(Ykei _ _ _ p Ykel Ykem(YkT5 YcZ)). Qed.
End QQ0.
Module QdK3.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM.
Import string.
Import QTO QCt QcL Qx8 QbH Qnx QP6 Qo4 Q4X Q5X QFV Qw9 QxQ Qyn QdJB QdJ7 Qqx QlK QQ0.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Fixpoint listed(l:list(mlstring*N))f:=match l with[]=>None|(g,n)::r=>if bool_decide(f=g)then Some n else listed r f end.
Lemma listed_in l f n:listed l f=Some n ->List.In(f,n)l.
Proof. induction l as[|[g m]r IH];intro H;[discriminate H|];cbn[listed]in H;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst g;injection H as<-;left;reflexivity|right;exact(IH H)]. Qed.
 
Definition Ykep:list(mlstring*N):=[(strlit "trap_with",26);
(strlit "alloc",84);
(strlit "memzero",2590459777786);
(strlit "htab_new",441);
(strlit "state_fresh_tx",3705);
(strlit "memeq",1088673528180);
(strlit "htab_get",1255862677210);
(strlit "heap_mark",2);
(strlit "heap_release",5);
(strlit "rlp_item_header",1000);
(strlit "scratch_release",5);
(strlit "rlp_validate_items",24500330418307569382939775373337541213868);
(strlit "rlp_item",161745781229400);
(strlit "rlp_decode_fully",161745781229418);
(strlit "mpt_fail",5);
(strlit "rlp_list_to_slices",195961234950200);
(strlit "acct_empty",122);
(strlit "memcpy",3825909825638);
(strlit "sk_make",7651819651290);
(strlit "nodedb_lookup",1255862677235);
(strlit "te_new",2590459777878);
(strlit "msg_new",2590459777878);
(strlit "htab_item",53);
(strlit "st_le64",74);
(strlit "u256_eq",29);
(strlit "lst_new",194);
(strlit "lst_push",3825909825783);
(strlit "lst_upsert_idx",442721861594939064569);
(strlit "bal_list_remove_idx",70575579403538810898811579334524);
(strlit "u256_from_be",1199038364791120855182);
(strlit "frame_mem_release",5);
(strlit "u256_mul",707);
(strlit "acct_copy",3825909825731);
(strlit "u256_add",57);
(strlit "u256_is_zero",17);
(strlit "extract_deposit_data",3652455345724040349323);
(strlit "requests_append",3825909825777);
(strlit "u256_fits_word",15);
(strlit "u256_sub",73);
(strlit "tx_chain_id",306);
(strlit "count_tokens_in_data",368934881474191032317);
(strlit "min",9);
(strlit "calculate_total_blob_gas",7);
(strlit "u256_lt",65);
(strlit "fee_mul",1729);
(strlit "calculate_blob_gas_price",803469022129495138740445509528334983873955396630439262169003);
(strlit "u256_add_carry",59);
(strlit "is_valid_delegation",36);
(strlit "tx_has_access_list",12);
(strlit "tx_is_blob",12);
(strlit "tx_is_setcode",12);
(strlit "rlp_encode_word",350488137400481480848);
(strlit "rlp_list_header_len",128);
(strlit "udiv_small5",2308);
(strlit "max",9);
(strlit "htab_find_leaf",167189148973)].
Lemma Ykeq:(fun T=>List.forallb(fun x=>match YaW T(fst x)with Some n=>n=?snd x|None=>false end)Ykep)capped_prices=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yker:list(mlstring*N):=(strlit "keccak256",YkUy)::(strlit "rlp_write_header",380)::(strlit "htab_set",YkRK)
::(strlit "trie_lookup",trie_lookup_price)::(strlit "decode_witness_to_mpt",capped_decoder_price)::Ykep.
Definition layers:list(mlstring*N):=[(strlit "clear_account_preserving_balance",2187412622648722636570639784758199);
(strlit "compute_contract_address",350488822919677950361);
(strlit "rlp_encode_list_header",384);
(strlit "rlp_encode_bytes",3825909826051);
(strlit "set_account_balance",1093706311324933168738513697032979);
(strlit "increment_nonce",1093706311324933168738513697032984);
(strlit "check_transaction",803469022129495138740445509528334983875523372598491372787366);
(strlit "validate_transaction",1033017669216408418899);
(strlit "calculate_intrinsic_cost",1033017669216408418791);
(strlit "create_ether",1093706311324933168738513697033042);
(strlit "modify_state_commit",1093706311323789467946654542836621);
(strlit "destroy_account",1093706311323789467888845978516799);
(strlit "destroy_storage",1093706311323789467832126087725211);
(strlit "jdel",6337635180394);
(strlit "acct_is_empty",1088673528228);
(strlit "set_account",56719890791579);
(strlit "jset",56719890791569);
(strlit "incorporate_tx_into_block",24015625209980529194322092325751184662091242191251904498038283836736025);
(strlit "merge_tx_into_block",17571541114596034638715835984434530063534509034540849);
(strlit "htab_union_into",952555152518169138808732485776159);
(strlit "update_builder_from_tx",24015625209980529176750551211155150023375406206817374434503774802195170);
(strlit "remove_storage_write",70575579403538810902579167366358);
(strlit "htab_del",1255862677366);
(strlit "add_storage_write",442721967382900997932);
(strlit "idx_start_storage",10954749752361119730293);
(strlit "get_pre_tx_storage",10954749684163499461685);
(strlit "ws_get_storage",10954749630013655818664);
(strlit "ws_storage_trie",8612008981024344980589);
(strlit "ws_storage_root_of",1143700630607164150364);
(strlit "stor_lookup",2511725354439);
(strlit "add_code_change",442721914488920031966);
(strlit "add_nonce_change",719423075594563306181);
(strlit "bal_remove_change",70575579403538810900067442011756);
(strlit "add_balance_change",442721914488920031960);
(strlit "bal_ensure_account",52893980967374);
(strlit "idx_start_account",1143700754289225162560);
(strlit "get_pre_tx_account",1143700683501145116139);
(strlit "ext_code_of",1143700853268117398578);
(strlit "get_code",65234873027958);
(strlit "ws_get_code",2344536205448);
(strlit "get_account",1143700788033244370610);
(strlit "get_account_optional",1143700788033244370478);
(strlit "get_pre_state_account_optional",1143700735139263404694);
(strlit "ws_get_account_optional",1143700630607164150350);
(strlit "decode_account_from_leaf",1143699139850593075372);
(strlit "rlp_item_total",24500330418307569382939775373337541214890);
(strlit "ws_account_leaf",1490756571074873);
(strlit "record_pre_state_read",51638118288557)].
Fixpoint layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>match FLOOKUP Yh f with Some(_,(p,_))=>match YmC(listed(r++Yker))2 p with Some m=>m<=?n|None=>false end|None=>false end&&layered r end.
Lemma Ykes:layered layers=true.
Proof. vm_compute;reflexivity. Qed.
Section Table.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma Yket f n l ps p sh:YiD root start(listed l) ->FLOOKUP Yh f=Some(ps,(p,sh)) ->Yb2 root start p n ->YiD root start(listed((f,n)::l)).
Proof. intros E D B;refine(Yau7 root start(listed l)f ps p sh _ E D _);intros x[= <-];exact B. Qed.
Lemma YeK5:FLOOKUP Yh(strlit "htab_set")=Some(match FLOOKUP Yh(strlit "htab_set")with Some(ps,_)=>ps|None=>[]end,(Yi guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykeu:FLOOKUP Yh(strlit "trie_lookup")=Some(match FLOOKUP Yh(strlit "trie_lookup")with Some(ps,_)=>ps|None=>[]end,(Yi guestFn_trie_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykev:YiD root start(listed Ykep).
Proof.
intros f ps p sh n D Q;apply listed_in in Q;pose proof(proj1(List.forallb_forall _ _)Ykeq _ Q)as C;cbn beta iota delta[fst snd]in C.
destruct(YaW capped_prices f)as[m|]eqn:P;[|discriminate C];apply N.eqb_eq in C;subst m;exact(Ye1 root start _ _(capped_prices_sound F f ps p sh n D P)).
Qed.
Theorem Ykew:Yb2 root start(Yi guestFn_decode_witness_to_mpt)capped_decoder_price ->YiD root start(listed Yker).
Proof.
intro Decoder;unfold Yker.
refine(Yket _ _ _ _ _ _(Yket _ _ _ _ _ _(Yket _ _ _ _ _ _(Yket _ _ _ _ _ _(Yket _ _ _ _ _ _ Ykev YkaO Decoder)Ykeu _)YeK5 _)YkUz _)Ya67 _).
- exact(Ye1 root start _ _(trie_lookup_work F)).
- exact(Ye1 root start _ _ YkRM).
- exact(Ye1 root start _ _ YkV0).
- exact(Ye1 root start _ _ keccak_price).
Qed.
Lemma Ykex l:layered l=true ->YiD root start(listed Yker) ->YiD root start(listed(l++Yker)).
Proof.
intros L B;induction l as[|[f n]r IH];[exact B|].
cbn[layered]in L;apply Bool.andb_true_iff in L as[Q L];specialize(IH L).
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(YmC _ 2 p)as[m|]eqn:W;[|discriminate Q];apply N.leb_le in Q.
refine(Yket f n(r++Yker)ps p sh IH D _).
intros s r0 t k At M E Nt K;exact(N.le_trans _ _ _(YW4 root start _ 2 IH p m W s r0 t k At M E Nt K)Q).
Qed.
End Table.
Definition Ykey:=layers++Yker.
 
Definition YQS f:=match listed Ykey f with Some n=>Some n|None=>YatW YatS YZB f end.
Theorem covered_table:covered_starts(fun _ _ s0 k=>YiD QG.entry_call(set_clock k s0)YQS).
Proof.
refine(YbT _ _ _ decoder_capped);intros input ctxt s0 k D f ps p sh n L Q;unfold YQS in Q.
destruct(listed Ykey f)as[m|]eqn:P;[injection Q as<-;exact(Ykex _ _ layers Ykes(Ykew _ _ D)f ps p sh m L P)|].
apply Ye1;exact(Yatb _ _ _ _ _ L Q).
Qed.
End QdK3.
Module QdK4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp YkZJ YkZ4 Y6J Ytg Yai YhS.
 
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
Theorem Ykez:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yai sys ->YkZl Yai sys inner_limit).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root st At Ms A.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YkZQ input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YkaK input ctxt s0(k+1)0 D U1 P1 Scans(Yf0 1 sys) (Yf0 1 st)
(YlO 1 _ _ _ _ Root) (YlO 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
Theorem Ykf0 m t:Y6J m YFp=Some t ->Yjx message_body m ->Yjx Yai t.
Proof.
intros Q Msg;refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _(Yav _ _(YkZd YcZ Yfy)Ykez)Msg)))).
intros input ctxt s0 k(D&Facts& (Count&Inner) &Message)sys r u0 j Root Ms Run Good Work.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
refine(Ybrt Yai sys m YFp t Q _ _ sys r u0 j(reached_root _ _)Ms Run Good Work).
- intros u ru tu ju At;exact(Message u ru tu ju(Yn _ _ _ _ _ _ Root At)).
- intros u ru tu ju At Mu;exact(Yka0 Yai sys(Count sys Root) (Inner sys Root)u ru tu ju(conj At(YkZ8(set_clock k s0)u 0 M B U P(Yn _ _ _ _ _ _ Root At) (N.le_0_l _)))Mu).
Qed.
Theorem Ykf1 p m t:Y6J m YFp=Some t ->Yjx message_body m ->YJJ p ->YJJ(replaced p Transactions(window_rows t)).
Proof. intros Q Msg H;apply YC5;[exact H|exact(YkSu _(Ykf0 m t Q Msg))]. Qed.
End Facts.
End QdK4.
Module QdK5.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qbx Qkm QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Q29.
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
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qlg Qcu QtD Qcnm Q2Y Qcop Q64 Qad QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6 QchU Qcha Qchb Qc8j QcM Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae Qchm Qchl QTH QBT QfM QgT QnM QMJ Qtz Qcmv Qcnk Qcnl QcsB QcoT QcoU QcoV QcsC QcsG Qib Qpf QgF QO2 QEI QcsH QaX Qbw QbT Qb2 Qbz Qb5k QhQ QmA QiL Qchj QcsI QcsJ QcuA Qcu9 Qcnu QcoR QND QdBJ QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutBind.
Import QdBN.OpusSystemCutAreaPublication.
Import QdBO.OpusSystemCutLaterReady.
Import QdBP.OpusSystemCutHistoryDriverTables.
Import QdBP.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qd3Q Qr4 QdX QsS.
 
Lemma Ykf2(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first prev(Q:word 64->N->Prop):YWA sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q ->YWA sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev(fun _ _=>False).
Proof.
intros(initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
exists initialX;split;[exact Cb|split;[exact Warm|split;[exact Pair|split;[exact Origin|split;[exact Index|split;[exact Workspace|]]]]]].
refine(YjQB b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input _).
intros hp parts records zones((origin&registry&regions&G0&A0&Pr&Rg&Rw) &Ix).
split;[|exact Ix].
exists origin,registry,regions;split;[exact G0|split;[exact A0|split;[exact Pr|split]]].
- intros c k J;destruct(Rg c k J)as[E|(E&_)];[now left|right;split;[exact E|intros p0 k0[]]].
- intros ad r J;destruct(Rw ad r J)as(R1&R2&_);split;[intros c k Seg;split;[exact(proj1(R1 c k Seg))|intros p0 k0[]]|split;[exact R2|intros p0 k0[]]].
Qed.
Definition Ykf3(start sys out en:S)packet bs pl rows n bo arr:=exists(tx log buf cell dir:word 64) (floor:N) (stop msg fence first nib:word 64) (tailfin:S) (prev:table_instance) (v:word 64),let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YdW start sys bs arr) /\
(w2n(YE bs)+52<=w2n dir) /\
(w2n dir<=w2n buf) /\
(Yak bs tx) /\
(w2n(YE bs)+52<=w2n arr+128) /\
(w2n pl+64<=w2n bs) /\
(w2n(YE bs)+52<=w2n bo) /\
(w2n bo+72<=dimword 64) /\
(2701131776<=w2n msg) /\
(FLOOKUP(globals en)YbC=Some(ValWord buf)) /\
(FLOOKUP(globals en)YaH=Some(ValWord nib)) /\
let lo:=N.max(w2n nib+64)(w2n YG)in(lo<=w2n bs) /\
(lo<=floor) /\
(lo<=w2n arr+128) /\
(w2n bs+80<=w2n buf) /\
(w2n buf+64<=w2n tx) /\
(aligned 3 buf) /\
(w2n bo+88<=w2n arr) /\
(w2n arr+128<=w2n buf) /\
(w2n arr+128<=floor) /\
(w2n bs<=w2n arr) /\
(w2n tx<=w2n packet) /\
(w2n packet+96<=w2n stop) /\
(Ykw en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
((forall w q,YaC en w q ->YmP bs arr tx packet q/\YiK bs buf q)) /\
(YlM en dir) /\
(Yl9 tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop) /\
(Yo5 en dir tx) /\
(YqS tailfin en tx packet) /\
(Ys9(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first) /\
(YaC sys v prev) /\
((forall w0 i w q,YaC sys w0 i ->YaC en w q ->YpP tx i q)) /\
((forall h,Yo sys h ->w2n h<=w2n tx)) /\
((forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev)) /\
(Ya out(strlit "pl")pl) /\
(w2n msg+176<=w2n packet) /\
(FLOOKUP(globals sys)YbC=Some(ValWord buf)) /\
(Ybc start pl) /\
(w2n YG<=w2n pl) /\
(w2n bs<=w2n dir) /\
((forall a,YgR pl bo a ->YfA owns lo bs arr buf a)) /\
forall b,reached Ybm en YbB b ->Yl b=Yl en ->YeZ b bs arr/\Yb1 b tx/\
YWA sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev(fun _ _=>False).
End QdK5.
Module QdK6.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qbx Qkm QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Q29.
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
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qlg Qcu QtD Qcnm Q2Y Qcop Q64 Qad QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6 QchU Qcha Qchb Qc8j QcM Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae Qchm Qchl QTH QBT QfM QgT QnM QMJ Qtz Qcmv Qcnk Qcnl QcsB QcoT QcoU QcoV QcsC QcsG Qib Qpf QgF QO2 QEI QcsH QaX Qbw QbT Qb2 Qbz Qb5k QhQ QmA QiL Qchj QcsI QcsJ QcuA Qcu9 Qcnu QcoR QND QdBJ QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutBind.
Import QdBN.OpusSystemCutAreaPublication.
Import QdBO.OpusSystemCutLaterReady.
Import QdBP.OpusSystemCutHistoryDriverTables.
Import QdBP.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdK5 QsS Qcnf.
Local Definition scratchStart:N:=2952790016.
Theorem Ykf4 input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->reached YaV beacon(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->Ylg(Yi guestFn_process_unchecked_system_transaction)sys ret fin ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->YEK sys ->YbY start high ->YcG sys bs ->Yih sys(YcS(YhZ sys)) ->
(forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q) ->YQ9 sys bs arr ->exists out en packet,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfb en/\Ya en(strlit "out")packet/\Ykf3 start sys out en packet bs pl rows n bo arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Ywz _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YCI input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeG _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YM0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqa input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJA start sys bs arr Map(Qav.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycp _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjsm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjsn input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(YjsZ input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5E head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yb7 x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YSf start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7N input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yix5 _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Yt4 sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhcQ sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbC=Some(ValWord buf)).
{ rewrite(YVW sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgR pl bo a ->YfA region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfA;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBV sys bs tx arr owns).
pose proof(Y0m sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAE head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb6 20 owns q ->Yb6 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym2 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbO bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjsQ input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>YGl bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YGn bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YGm bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0(YGk bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y7q head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yak bs tx)by(unfold Yak;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(Yipb tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Ywy sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached Ybm before YbB b ->Yl b=Yl before ->YiiB sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\
forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,YnV last hp0 oldDir registry regions oldX c0 l0 ->YV p0 k0 c0 l0) ->YWA sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(YizI sys before b last prior Yfb bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev
hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia)
(YP _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjHR sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0 oldDir prev oldPacket registry regions records zones oldX(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear(YjHS sys before b Yfb bs pl rows n bo arr tx v prev dSys(YP _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)ltac:(change(Yby(Yl b)msg);now rewrite Frame)
(proj2(Ygb before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj(proj1(YirL sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first
reservation stop(YnV last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))PacketBefore))))as remaining.
pose proof(YirM sys x tailfin before b Yfb Yb7
bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBE(YnV last hp0 oldDir registry regions oldX))protected
HP(YP _ _(proj1 Map)_ _ Root)Seen(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head(Yck head x PrefixX))))Frame ThroughWords
ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);intros c len Piece d k0 Part;exact(proj2(proj2(proj2(Y8C oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))c len(Cov c len Piece)))ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source(YdX sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))ltac:(refine(YhK tailfin b tx TxFields _);intros spec In;pose proof(YNg spec In)as Small;change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec));rewrite Frame;unfold Yj;refine(proj2(proj2 Published)tx 72 _ _ _);
[left;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])AtArea
ltac:(intros ix KeyI ReadyI;pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);exact(Yj2i last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf
Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))Limits Room remaining)as obligations.
exact(Yir0 sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0(YBE(YnV last hp0 oldDir registry regions oldX))registry regions(Yj2g last sys prior bs arr prev hp0 oldDir oldPacket registry regions
records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YXa z0 sys bs tx h0 previous RowsZ ReadyZ Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exists out,before,reservation;refine(conj Out(conj To(conj Seen(conj Output _)))).
exists tx,log,buf,cell,dir,floor,stop,msg,fence,first,nib,tailfin,prev,v.
cbv zeta.
repeat(split;[first[assumption|lia|pose proof(w2n_lt arr);lia|change(w2n YG)with 2701132496 in*;lia|exact(Ych sys tailfin before bs tx DriverRows Pub)]|]).
intros b Site Frame.
cut(YeZ b bs arr/\Yb1 b tx/\
YWA sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev(YnX z0 h0 bs peers)).
{ intros(R1&R2&R3);exact(conj R1(conj R2(Ykf2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R3))). }
{ split.
2:{ split.
- refine(YhK tailfin b tx TxFields _).
intros spec In;pose proof(YNg spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YYD sys b bs tx arr _ _ RegistryB Arr(YdX sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))). }
Qed.
End QdK6.
Module QdK7.
Import Classical.
Import Ast HostMemory.
Import QxE Qk6 QaiC QOc QEU Qmw QNh Qu3 Qw1 Q44 QOp QS0 Q0U QL6 QA0 Q2i Qon Q2h Q2r QF5 Q3k QUk QQx QTc QMC QPX QUj QSB QUn QUM QUl Qml QRK QSX QU5 QSm QQ8 QPl QUz QUx QVm QVR QVn QUs QSI QUm QtI QHG QEA QYW QWj QQS QRb QVg QX1 QYu QYP QPN QZr Qqo QxG QPt Q0d Q2n QGH QLv QYJ QYt QWk Q2R Qkg QNI QX9 Q0y Q0b Qkj Q17 Q2C QYb QOg QZH Q2S Q1A Q3F Qzj QEv Q3j QD6 Q1X QZk QXe QFQ QFt QQ2 QME Q3q Q30 QXp Qwq QiI Q0V QTW QmR Q4V Q4q QMM QKZ Q5c QM7 QxJ Q1O QSa QZl QOQ QnS QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy QTX QEG QWp Qxn QHS Q3P QXE QYv Q2H Q3Y Qic Qhe Qgf QCY Q2T QZJ QCI QSL QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QLH Q3J.
Import Q5W Q6k QLG Q3N QED Qts QB0 QvU Q6w Q5x Q39 QTf QRk QQO Q4o QDp QOm QUu QM4 Qwu QPb QSx QXF QSv Qny QqA QMn Qod Q2u QTV Qjn QRx QSS QP9 QQs QHh QYd QIz QFE Qtn QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t QGm Q5M Qb4N.
Import SourceSemantics.
Import finite_map.
Import Qri Q6a Q4L QRm QF4 QtX QatU QWg QW3 QWX QXC Qawf Q7e QI9 Q0a QuP QIE QTj Qwa Qzm Qawd Q4i QatP Qat1 QBM Qawe QarL QCg Q1f QXA QGA QYq Q0j Qawi Qoy Q8n Qxa QnU Ql2 Qos Qvk QxB Qy3 QLC QOa QaAi QaB7 Qy5 Q3w QaBB Q4Y Q3d QaB6 QaCb Q1a Qx4 Q3n QJC Q27 Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e QZV QZQ QaCM QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu Qou QSs QRW QSF Qv2 QSG QyO QLR QPK QSp QTa QSH QTI QTB QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu QD0 QX7 Q9u QawX Qaxd Qaxe Q7Y QaEd QaE5 QsU QMh QQi QVB QVQ QSe QarM QSu QVa QUA QWf QYs QaDh QaE1 QGn QPf Qaxf Qaxg Q1K Qaqj Qa2b QaE2 Q3x QaE3 QaER QaES Qa0L QaET Qaxh Qaxi Qaxk QaY2 QaY3 QaY4 QaCE QarV Ql7 Qatr QauA Q7c Qacp Qaql Qaqm Q6E Qarv Qass Qau8 Qau9 Qast Qary Qard Qaru Qarr Qarz Qare QaYI QZW Qg5 QRN Qh0 QVZ QJO Q78 Qa0a Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qa11 Qa0W QaHm Qp5 Q79 Q8U Q8t Q4Z Q8V QaNl Qaap Qart Qars Q2M Qarx Qark Qarj Qaro Qarp Qaqh Qarq QaeL QabV QSl Q3G QVz Qabb Qabf Qabc QQc QQA QSd QIp Qr5 QQ6 QaAq QaAy QaJU QaJd QaJb QaJe QaJf QaJg QaJi QaAw QaJh QaAt QaJl QaJm QaJn QaJt QaZQ QaJq QaJk QaZR QaZS QaZT QaJo QaJr QaZV QaZU QaZW Qaat Qaav Qaaw QaZp QaZk QaZd QaZg Qaax QaJV Qaay Qaaz Qab2 QaXH QTd QDX QJy QaXz Qah7 Qaxl Qaxm Qaxn Qaxp Qaxr Qaxo Qaxs QaNK Qanr QaXX Q7Z QaWx Qaxu Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QlZ Qay2 Qay3 Qay4 Qay5 Qay6.
Import words alignment.
Import QBG QQe Qaxj Qcgf QchB QchC QchE QchD QchF QchM QchA Qcnk Qcnl.
Import Base.
Import Qb7l Qys QYk Qb7D Qb7d Qb7f Qb7B Q8G Qc5a Qb5W Qb4Z Qb81 QiG Qay8 Qay7 Qay9 Qb4j Qc5b Qc30 Qb80 Qavd Qce6 Qb0X QceC QceF QceG QcpH QuA Qcp4 QcpG Qce7 QceQ Q7d Qahn Qany Qane Q6r Q59 Q6L Qabp Q70 Qac2 Q6W Q6s QXv QacV QtA Qace QaiV Qayj QaiU QaiR QaiS QVN Qayi QavT Qacf Qayk Qayl Qaym Qabs QKN Q9b Qacg Q8u Qacu Qayn Qayo Qayp Qayq Qauy Qav2 QYi Q6H Qaz2 QazI QazJ QazK QanC QFu QazO Qlx Q5C Qb0N Qb0O Q6c Q8M QaiJ QaiK QaRa QaRb Qb0Q Qgy Qtl QZB QZP QzF QaF2 Q2q QV1 QCb Qaan Q52 Qac3 Q85 QAk QaNW QaNX Qxx Qabr QaNU QUh Q4Q QaNb Qb0R QaY9 QHX Q1U QLV QaYC QaYF Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS QQK QxR Qb0W Qac4 QEx Qpc QPV QaF1 QaF0 QMQ Q50 Qabq QaKS QaN7 QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QaRH QaRe QaYD Q28 Qabo Q0C Qv6 Qy8 Qrj Qvi QEi QzH QrU QF0 QBJ Qzp QDG QB7 QEt Q41 QXB QXj QKc Q3y QGa QIZ QaY5 QaY6 QaY7 QNT QK5 QOh QHm QcSe QcSm QQC QOD QPv QCB QLW QGu QxH Qym QA4 QBY Qvb QFI QcSl QcSn Qb0b Q0x Qb0Z QcSo Q7s QcSw Qjp QB1 QjF Qky QD9 QSV Qyp QZ6 QvW Qjz QVF QcSx QcSy QcSz QcT5 QYU QbnP Q5P QcSp QbnD QlS Qp6 QcT9 QcT6 QcTA QYY QcTF QTL QZG QNN Q4v QmQ QMt QN6 Qb0Y QcZw Qcal Qvf QuS Qcam Q8A Q5U QcbU QcbT QcbS QcbJ QcbK QcZz QcbX QcbW QcbR Qwz QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 Q5E Q8N Qca9 QcTb Qcbe Qcbb Qcbc Qcbd Qcbg Qcc4 QcZM QccB Q6Q Qcc6 QcZS QccC QccW QccV Qccg Qccp Qcd6 Qca3 QcaB Q80 Qca7 Qcd7 Qcaj QcYv QYw QYl QcTZ Qu5 QcP7 QJL QMs QOq Qw3 Qg2 QPW QJm Q1t QbNv Qxv QQ1 Q9P QbM4 Q6f Qi0 QZp QPQ QCZ Q7r Q9O Qm5 Q43 QdC Q1Y Qn5 Q95 QzQ QAZ QQd Q4w QXI QbDU QbAX QbAU QbAW Q1j QYG QW1 Q8X QbQ0 QMi Q8o QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QR7 QbPv QbPw QbPx QbPy QbPz QNz Q6g QDl Q14 Q2g QVu QbDl QGX QHE QNk QLg QHF QOX Q4h QVP QAO Q83 QBh QTP QBl QbDc QCU Q3p QbDd QbDe QbDf QQ5 QbDg QbDj Q0t QbPU QGd QbPj Q7n QbQ1 Q2D QbPZ QbPa QbPb QbPY QrW QbQ2 QZs QX5 Q0c QXw QKd QCM QtK QYa Q94 QJx QBc QJs QQv Qw7 QqG QNJ QNZ Q8I Q2E QMZ QJg QkK QIY QFV QlQ Qec QLE Qfi QyX QoA Qo8 Qsg QsR Qqd Qoe QO7 QVH QBF Q9t QUJ QDU Q9W QQo Q7a Qb9c Qb9a Qb9b Qb9h Q7f QBX Qmt QiO QqV Qyj Qks Qrl QB6 Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL Qo1 QwR QCT QDI QDE Qfh QF3 QBt QGY QHk QHc Qxy QHd QjI Qf1 QBP Qpa Qk7 QE0 Qpg QEk QAs QE1 QK6 QHu QM1 Q3H QOI QFm Q0B QrO Qq4 Qnd Qyr QvD QlY QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO QcB Q1F Q67 QUR QtN QbM QfN QBO QcT Qsz Qxs QoP Q5Y QaF4 QV2 Q8a QjU Quc QeY Qzz Qvy MessageFields QNs QWv QIW QJz QOt QVO Qy2 QDO QDT Qae3 QZ1 Qxp Q4N QGF QSD QSg QJ9 QHL QTR QNC QC2 QPT QNR QxX QI8 QbQ3 QxD QVi QVv QbQ4 Q9J Q9K QMT Q9Y QRU QWe Qb3x Qb3y Qvd QbCX QR8 Qes QwS QI0 QI2 QIA QKT QKl QlM QYr Q0M Q1b Qact QQV Qzq QT8 QCq QbQ5 QbQ6 QCx QbQ7 QbQ8 QbQ9 QbQA QbQB QbQC QbQD QVj QC5 QEN QTy QKF QagN QaqQ QaqS QadR QadQ Qa9P Qx9 QW2 QV5 QIT QpL QPz QJw QNw QbRJ QBx QbRK QAP QaKA QDn QYC Qk5 QQJ QFf Q1I Q3f Q0L QQp Q2Z QOV Q3I Q2f QYT QYE QBW QwF Qsk Qx3 QG3 Qvz Qto QCo QCp QFH QGK Qju Qyi QGW QIN QzM QxC QqB Qw2 Qq5 QD5 Q0w QNd Q2V QJ2 QLs Q3o QTt QnO Q36 QZb Q3O QyQ Q0k Q4l QYV QLN QT5 QDA QLO Q2l QQR QSA QmH QVr QVA QSJ QVI QSC QAF QBe Qt2 QBs QuG Q8s QlT Qrk QXM QYX QAw Qqn QH8 Qaya QaMh QWx QTn QakK QRG Q9L QSN QsL Qzh QbDZ QbbU Qwc QbNo Qbrd Qbfx QbiG QU4 QUG QQ4 Qbre Q8W Qbrt QEM QbA3 QbA0 QzS QAT Q87 QRV Q2k Qs5 QiJ Q9m Q3X QbQl QLT QKv QkL QAa QC1 QzI QZY Qwd Qkd Qqv QW6 Q46 Qr1 QwN Qwk QKY QVo QBo Qj2 QtV Quh QUU Qwo Q1Z QRZ Qyw Qyh QVG QP7 QpY Qpi Qnm QgB Q4S QrR QpP Qsi QeI Qgl Ql9 QkC QVx Qjh Qfa Qjt QjX QZm QGf QGC QUf QLP Q1P Q47 Q48 Qm9 Qxu QP3 QZL QzT QRe QMD QUB Q5w Qbrq Q8Q QVb QbQP Qa9c Qbri Qyk Q2w QAo Qbrj Qvo QGD QGh QVy QL5 QV3 QWd QAl QyE QXk Qe9 Qmi QNF QJ6 QyM Qn3 QXd Q5z QrE QSW QPP QTo QTu QFj Qga QC0 Q2d Qaad QMr Qof QPk QZ8 Qt4 QCe Qpm Qabx QWJ QqE Qly QhO QAI Q68 Qacy Q7U QUS Qcd9 Qb8a QcdA Qb8Z QbQO Ql8 Q7R Q6C Q19 Qbg2 Qbrv Qbrk Qbrl Qui QJv Qbrf Qbrg Qbfy Q8Z QbiE QU6 Q96 QfQ QnW QJE QbQz QNY Qb9u QVl QcZe QcZf QcZd QcZi QQ3 QoT Qxb QUT QbbT Qbru Qbrh QcZj Qbfz QcQj QbQE Q7h Q5v Qb6 QHf QcZg QcQ9 Q7j QcQX QcQa Q8O QcQA Q23 QRr Qku Q4z QQX Q8z QZI Q74 QpQ QDg QoF Qb5F Q9M QO9 QgQ QYh Q42 Q9v Qb5G Qb5H QbDB Q6h Q8H Q5L Qe2 Qrn QnZ QF9 Qnz QId Qpq Qw4 Q73 QzX Qmu QiL Q9Z Q7w Q0s Q5R Q9e QP2 QoD.
Import QOw Q90 QbQX Q7S Q7z QAv Q91 Q76 Q86 QMF QhC QQ9 QbQY QQz QPa QSO QDC QBr Qql QRa QFp Qmd Qi3 QfE QIj QkP Qc0 Qlv Qf5 QjV QeF Qki Qka QkX QdZ QiX Quq Qqe Qum RunInvCont Qot Qux Qh7 Qtw QE6 QBS QFC Qfl QH0 QEd QHw QHJ QxS QHR QIi Qzv Qya QzG Qgg QBA QfI QEf QC9 QDr QDJ QyF Qvr Qvg QvC Qvu Quf QsC QAd QmJ QDw QEH Qrh QEu QDW QgP QxK QwY QDB QHz QFn QHD Qtq Qzk QDq QEo QER QHe Qdr Qgd Qs0 Qpb Qpx QkY Qmy QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qv9 QA2 QA5 QEW QGv QGQ LowCells QGU QGV QGw QGB QiZ QFU QG4 QFL QiV QA9 QHv QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg QgK Qfc Qkh QG7 QE9 Qsh QAR QCi Qtx Qqq QD1 QFd QsO QsG QAD QDk QuU QCn QCP Qwt QDa QH4 QgN Qu7 QH5 Qob QHA Qwr Qh2 QH3 QIF QIQ QIC QJI QKg QI5 QJT QJV QKh QJW QKr Qm2 QKz QJU QKf QKn Qmv QJG QJF QKe QiW Qik QbH Qkl QIB QeM QnP Qiy Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QdP Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll Qy4 QjL Qxe Qx6 QfR QyB QxU Qy6 QzU QAE QIJ QIO QIV QkU QIP QJn QKo QJY QKx QgE Qfe Qc5 QcH QlW Qfn Qhi Qnh QoL QoV QiY QmS QkR QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QJo QIR Qqj QKt QfK Qyv Qua QKW QJZ QJf QIt QIb QHC QGP QHY QtQ QoM QFM QBV QBw QIa Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QjC QKX Qws QlD QvQ Qsb QA3 QDH QDY QDZ QD8 QDy QDz QK4 Qyl QxM Qxj QuX QGj QLd QKQ Qqp Qow QqO QKA QEZ QGJ QKu QLl QxV QIv QoJ QCA QGk QG9 QHK Qnq QvF QDM QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect QLm QLe QJQ QpI QrB Qxg QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QAf QLh QLp QJ0 QLw QE5 QLA QLq Qkw Qph Qs1 Qnl QlC QqF QA1 Qi6 QdI Qj0 Qcd QpB Qsq QES QLr QGZ QGc QAS QIS QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw Qvl QCy Qn6 FirstDirectRows QvR QmI QgH QNB QJa QNf QHZ QKw QKm QKU QI4 Qxm QEY Qcp QMj QJS Qi5 QFw QHl QEg QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ QNo QGS QOu QGl QLu QFF QIf Qp2 QMU QOo QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Quo QQj QBg QKR QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QbU QdL Qi7 Qjx QgA Qlk Qa2 QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qo3 SiteEm Qr0 QsF Qix Qkp QkV Qmz Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qtr QsN Qtj Qm8 CoreSites3 QaY QqX Qd0 QsA Ql3 Qy1 Qy9 QoZ Qoj QiF QxP QCQ Qq6 QgC Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr QbQa QBu QNS QPY Qv3 QpU SiteTracker QbQJ Qcx QcY QWy QIe QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdV QHQ Qrg Qwj Qtm Qk3 Qcl QcP Qrv QPM QQh QhF QAJ QDx Qfw Qc8 Qsa Q77 Qbg Qbn QOx QHM Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq QbQr QbQt Q2W Qu1 Qns Qdm QpK Qqa QkA QP1 Qyu QaJu QlL Qvt Qpj QLf QLb QpR Qxw QLS Qmn Qpw Qkr QbB QLJ QdU QxW Qx5 Qgw QET QN8 QbD Qpz Qbt QbX Qrx QDm Qkf QSk QCO QadL Qja Qde QbJ Qe5 QnJ Qje Qeh Qpy Qy7 QL2 Qa0 QN9 QmY QIq QY0 QlJ QqJ QwG Qkx QBK QaMf QxF QbQu QN4 QXc QqD QyS Qjr QzE QFz Qxd QtW QJK QtU QJA QZ5 QzV Qwe Q3g QbKp QjO QRo Q6j QcdB QcdC Qh5 QpS Qf9 Qi1 QbrK QcZ QxY QbrL Qqz Qap Qqy Qgq QbrM Q49 QHt Q0u QZK QrM QbY Qc7 Qci QdM Qd5 Qcc QjA QlN QjW QmZ QqP Qiz QoB Qrd QbG QaU QbS QnA Qdj Qk1 Qbl QgI Qpv Qj8 QdG QpW QqU Qeg Qj4 Qmh Qil Qb4 QmL Qd3 QkT Qp7 QlO Qgx QjG Qq1 QjM Qi8 QtP Qta Que QvH Qu9 QpF Quj Qvn Qve QtY QvK QvM QvO Qre Qq8 QsZ Qsf QsM QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 Qbk Qnu Qcw Qlw QoU Qk9 QdE Qb0 QkJ Qd2 Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qmj Qrb Qoo Qps Qro QiM Qqf Qfq Qr2 Qoc QbZ QiR Qjc QmP Qmp Qko QfS QsI QnE Qnc QtR QoH Qn4 Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm QqY Qe7 Qh4 QkD QvX QvY QBb QkQ QkF QmO Qul Qvp Qjd Qte QuH Qb5i Qzu QPI Qet QjB Qch Qjv Qjj QxT Qv5 Qia Qwm QjE QwX Qqu QvN QmX Qt3 Qh9 Q66 QCj QqZ Qcdk QQN QCR QOe QcJa QcJT Qcdu Qcdm Qyb Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp QcYa QbK QpG QON Qey QfL QiE Qb5 Qhr Qdz QhU QaJ FrameIterationWork Qba QoG Qa1 Qcg Qcr Qej Qer QdF QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 QkG Qct Qcu QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW QKC Qoq QJd QsJ QvZ Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ Qlc QMv QdY QcZJ QbV QcVK QtC QZe QeN QjT Qcv Qiq QoR Qwf Qlz QrJ Qm4 Qid QrC BBCopy QeZ Qr6 Qln QuZ QrA QjD QfP QgR Qbx Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus QBT Qanx Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Q9w Qgo Qcd8 QRI QLK.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbXK QcBt Qc2z QTZ QbWe QcdD QJp QpT Qur QIL QcHI QWS QMy QpE QoO Qqt QXD QcHL QcHP QSM Q81 Qc2y Q4F QGe QcHD QlA Qcdv QiB QHr Qzw Qcdz Qcdy QXW Qcb Q7C QcC6 QUW QmU QT9 QcoJ Q5F Q6S QNx QcoK QcoL QcoM QkI Qjw QE3 Q1e QUK Qew Q0S QMm Qvj Q0i Q1g QTx Q1h QOE QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qzn QtD Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX Q22 QiN Qbc Qbv QaZ QaT QaB Qb7 QgG QKB QeH QHq QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq Q0X QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qq9 QbW Qam QcA QaM QaV QeC Qd7 Qq7 QPH Qbm Qda Qbj Qex Qdw Qlo QaP Qud Qca Qmr Qc2 QdQ QjR Qay QDP Qdc Qb1 QaH QgU QaD Qcq QhH QXg QoY Qru QbQ QdD QJi Qa7 Qn7 Qcm Qbs Qjg QvP QpD QaS Qco QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qdu QYy Qig Q15 Qgr QQu QRj Q1B QVV QPp QQH QYz Q3r Q3Q Q4m QBE QtJ Q4C Qjs QnF Qk4 Qq2 Qib QS3 Qce3 QLD QZ3 QaK QaF QwI QcoQ Qb1N QBL QND QcoR Q1C QRp Qcov Qu2 Qcop Qcu9 QcsJ QcH4 Qdt QLL Qc5Z Qcu2 Q62.
Import panProps.
Import QXV QB8 QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF QEE QnM Qfd Qhz QkS Qep QFR QOr QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v QSb Q2G Q2t QwC Qdh Qcge Qcgg QWP Q99 QK0 QcnX Qad Qcn Qab Qne Qb8x Qcni Qcnd Qcnf Q3i QchK QchI QchH Q97 QTH QrD Qcnj QYo QaW QPm Qc8y Qcan Q29 Qmm Q4n QchT Qvm QfM Qbf QQw QgF Qtz QfO QAM QDu Q8p QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qkm QaQ Qbd Q9G QCJ QeT QMH Qsj Qls QPo QWB QMJ QUC QyY Qax Qcnm.
Import QA6 Qcnn Q2Y Qcnr QcnT Qc5C Qaw9 QgT Qvv QcnU QcnW Qav QiT Qd3Q Qd3R Qd3U Q7k QdBI QdBJ Qd3T Q64 QaiD QW9 QcuG Qj6 QcpI Qtt QTK Qdp Qlg QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutExtTarget.
Import QHy.OpusSystemCutEntry.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qbx Qkm QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Q29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qlg Qcu QtD Qcnm Q2Y Qcop Q64 Qad QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6 QchU Qcha Qchb Qc8j QcM Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae Qchm Qchl QTH QBT QfM QgT QnM QMJ Qtz Qcmv Qcnk Qcnl QcsB QcoT QcoU QcoV QcsC QcsG Qib Qpf QgF QO2 QEI QcsH QaX Qbw QbT Qb2 Qbz Qb5k QhQ QmA QiL Qchj QcsI QcsJ QcuA Qcu9 Qcnu QcoR QND QdBJ QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutBind.
Import QdBN.OpusSystemCutAreaPublication.
Import QdBO.OpusSystemCutLaterReady.
Import QdBP.OpusSystemCutHistoryDriverTables.
Import QdBP.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qc31 QEd QEI QeS Qb4j Qb7o Qaxm QzK Qbp9 Qfo.
Import QdBP.OpusSystemCutFirstScan.
Import QdBP.OpusSystemCutFirstSeed.
Import QdBP.OpusSystemCutFirstMark.
Import QHy.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdK5 QsS.
Local Definition scratchStart:N:=2952790016.
Theorem Ykf5 input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->reached YaV beacon(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->Ylg(Yi guestFn_process_unchecked_system_transaction)sys ret fin ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->YEK sys ->YbY start high ->YcG sys bs ->Yih sys(YcS(YhZ sys)) ->
(forall w q,YaC sys w q ->forall c l,YZ q c l ->w2n c+l<=w2n bs) ->Ysf sys bs ->sourceBase<=w2n lo0 ->
(forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->initialized_builder_tables sys lo0 key YvS) ->exists out en packet,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfb en/\Ya en(strlit "out")packet/\
Ykf3 start sys out en packet bs pl rows n bo arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Ywz _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YCI input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeG _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YM0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqa input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJA start sys bs arr Map(Qav.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycp _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjsm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjsn input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(YjsZ input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5E head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yb7 x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YSf start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7N input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Yt4 sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbC=Some(ValWord buf)).
{ rewrite(YVW sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgR pl bo a ->YfA region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfA;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBV sys bs tx arr owns).
pose proof(Y0m sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAE head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb6 20 owns q ->Yb6 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym2 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbO bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjsQ input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>YGl bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YGn bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YGm bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0(YGk bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y7q head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yak bs tx)by(unfold Yak;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(Yipb tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Ywy sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YP _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Ych sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(Yjss sys bs BaseBs InitBlock)as(old0&Rows0&Ready0).
destruct(YhTT sys bs arr BaseBs InitBlock)as(Based0&tab0& (Slot0&Zero0&_)).
assert(OuterEmpty:Qc30.YwR before bs).
{ refine(Yjst sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as<-;exact Zero0. }
destruct(YePR sys before _ CodeSys Seen)as(NameS&NameD).
pose proof(proj2(Yal _ _(proj1 system_account_index_name)_ _ _ _ CodeSys(proj2 system_account_index_name)Seen))as NameA.
assert(DirB:FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof PacketBefore as(_&_&_&_&_&_&_&_& (_&DirB&_) &_);exact DirB. }
pose proof(Slab0 buf BufKey)as Slab.
assert(lo0=dir).
{ pose proof Slab as(_&N1&_);change(FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord lo0))in N1.
rewrite NameD,N1 in DirB;now injection DirB. }
subst lo0.
assert(ClearSlab:forall q,(forall c l,YZ q c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf) ->target_clear sys bs tx arr q).
{ intros q Span;exact(Yjsv sys bs tx arr dir buf v prev q BaseBs InitBlock OldCache(LowCache v prev OldCache)ltac:(lia)ltac:(lia)ArrDir BufEnd Span). }
assert(Builder:forall b,reached Ybm before YbB b ->Yl b=Yl before ->YeZ b bs arr/\Yb1 b tx/\
YWA sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev(fun _ _=>False)).
{ intros b Site Frame.
pose proof(YdX sys before b bs tx Frame Whole)as WholeB.
assert(FieldsB:Yb1 b tx).
{ refine(YhK tailfin b tx TxFields _).
intros spec In;pose proof(YNg spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(Yjsu sys b bs tx arr _ old0 Rows0 Ready0 WholeB Based0 ltac:(lia)Arr)|split;[exact FieldsB|]].
assert(TablesB:Y7 before bs tx msg fence first owns).
{ pose proof(PassX protected(proj1(proj1(proj1 LiveX))))as RT.
destruct Source as(_&Db&Bb&Keep&Keys).
assert(Fit96:w2n reservation+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
pose proof RT as(_&_&_&_&_&_&_&_&TL&MF&_).
refine(Yej before bs tx msg fence first owns protected(Yh4D tailfin before bs tx msg fence first protected reservation bytes RT(or_introl Own)ltac:(unfold bytes;lia)ltac:(lia)ltac:(lia)Room Fit96(Keys(strlit "heap_ptr")ltac:(cbn;tauto))(Keys(strlit "bs")ltac:(cbn;tauto))(Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)
(fun p l J=>or_introl J)). }
destruct(Ygb before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj TablesB PacketBefore))as(Tb&Pb).
assert(DomB:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal memaddrs Frame)(YbD _ _ _ _ Seen)).
assert(ByteB:be b=be sys)by exact(eq_trans(f_equal be Frame)(QQw.reached_byte_order _ _ _ _ Seen)).
pose proof(f_equal(@globals 64 HostMemory.HostMemory)Frame)as GlobalsB;change(globals b=globals before)in GlobalsB.
assert(WordsB:forall q,(forall c l,YZ q c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf) ->forall c l a,YZ q c l ->YB c l a ->memory b a=memory sys a).
{ intros q Span c l a Seg Ca;pose proof(Span c l Seg).
exact(eq_trans(f_equal(fun u=>memory u a)Frame)(ThroughWords q(ClearSlab q Span)c l Seg ltac:(lia)a Ca)). }
assert(SlabB:initialized_builder_tables b dir buf YvS).
{ apply(Yjsp sys b YvS dir buf Slab DomB).
- intros r I;rewrite GlobalsB;cbn[YvS List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];[exact NameD|exact NameA|exact NameS].
- intros q Span a Ca;exact(WordsB q Span _ _ a(or_introl(conj eq_refl eq_refl))Ca).
- intros r I;cbn[YvS List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];unfold YOe,YkF;cbn[record_key_size record_stride builder_size builder_stride];intuition(vm_compute;congruence).
- exact LoLow. }
destruct(YeuV sys dir buf tx LoLow BufEnd Slab)as(ac&st&edge&_&Ns&_&_&_&Rs&Sa&Ss).
assert(SpanS:forall c l,YZ st c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf).
{ intros c l Seg;pose proof(Ss c l Seg)as(E1&E2).
pose proof(Sa _ _(or_introl(conj eq_refl eq_refl)))as(E3&E4).
destruct Rs as(BaseS&_&StrideS&ContentS).
destruct(Yhi sys tx _ _ _ _ ContentS BaseS StrideS c l Seg)as(_&Wide&_);lia. }
pose proof Tb as(hb&_&_&_&Hb&_&_&_&TxH&FenceH&_&_&_&_&_&_&_&_&_&FitB).
pose proof(proj2(proj2(FitB _ _(or_intror(conj eq_refl eq_refl)))))as EndB.
assert(StB:YaB b hb st).
{ refine(YeOE sys b tx hb st Rs ltac:(lia)DomB ByteB _).
intros c l a Seg Ca;exact(WordsB st SpanS c l a Seg Ca). }
assert(NsB:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx st)))by(rewrite GlobalsB,NameS;exact Ns).
refine(Yjsr sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev(YP _ _(YP _ _ CodeSys _ _(reached_child _ _ _ _ _ _ Seen ltac:(rewrite system_incorporate_shape;apply seq_left_run)))_ _ Site)Tb Pb(Yze before b dir(w2n tx)Frame(proj1 Limits))SlabB LoLow Geo BsFloor Room Size FieldsB _ _ _).
- change(Yby(Yl b)msg);rewrite Frame;exact FinishWarm.
- exact(Yjsw sys b bs pl rows n bo arr tx log buf cell dir floor reservation _ st hb Pb FieldsB WholeB(ClearSlab st SpanS)Hb NsB StB BsFloor ltac:(lia)ArrDir BufEnd(fun c l Seg=>match SpanS c l Seg with conj A(conj _ B)=>conj A B end)).
- exact(Yf0y sys b tx hb st HP Ns Rs NsB StB). }
unfold lo in L.
assert(Path:reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exists out,before,reservation;refine(conj Out(conj To(conj Seen(conj Output _)))).
exists tx,log,buf,cell,dir,floor,stop,msg,fence,first,nib,tailfin,prev,v.
cbv zeta.
repeat(split;[first[assumption|lia|pose proof(w2n_lt arr);lia|change(w2n YG)with 2701132496 in*;lia]|]).
exact Builder.
Qed.
End QdK7.
Module QdK8.
Import Classical.
Import Ast HostMemory.
Import QxE Qk6 QaiC QOc QEU Qmw QNh Qu3 Qw1 Q44 QOp QS0 Q0U QL6 QA0 Q2i Qon Q2h Q2r QF5 Q3k QUk QQx QTc QMC QPX QUj QSB QUn QUM QUl Qml QRK QSX QU5 QSm QQ8 QPl QUz QUx QVm QVR QVn QUs QSI QUm QtI QHG QEA QYW QWj QQS QRb QVg QX1 QYu QYP QPN QZr Qqo QxG QPt Q0d Q2n QGH QLv QYJ QYt QWk Q2R Qkg QNI QX9 Q0y Q0b Qkj Q17 Q2C QYb QOg QZH Q2S Q1A Q3F Qzj QEv Q3j QD6 Q1X QZk QXe QFQ QFt QQ2 QME Q3q Q30 QXp Qwq QiI Q0V QTW QmR Q4V Q4q QMM QKZ Q5c QM7 QxJ Q1O QSa QZl QOQ QnS QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy QTX QEG QWp Qxn QHS Q3P QXE QYv Q2H Q3Y Qic Qhe Qgf QCY Q2T QZJ QCI QSL QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QLH Q3J.
Import Q5W Q6k QLG Q3N QED Qts QB0 QvU Q6w Q5x Q39 QTf QRk QQO Q4o QDp QOm QUu QM4 Qwu QPb QSx QXF QSv Qny QqA QMn Qod Q2u QTV Qjn QRx QSS QP9 QQs QHh QYd QIz QFE Qtn QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t QGm Q5M Qb4N.
Import SourceSemantics.
Import finite_map.
Import Qri Q6a Q4L QRm QF4 QtX QatU QWg QW3 QWX QXC Qawf Q7e QI9 Q0a QuP QIE QTj Qwa Qzm Qawd Q4i QatP Qat1 QBM Qawe QarL QCg Q1f QXA QGA QYq Q0j Qawi Qoy Q8n Qxa QnU Ql2 Qos Qvk QxB Qy3 QLC QOa QaAi QaB7 Qy5 Q3w QaBB Q4Y Q3d QaB6 QaCb Q1a Qx4 Q3n QJC Q27 Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e QZV QZQ QaCM QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu Qou QSs QRW QSF Qv2 QSG QyO QLR QPK QSp QTa QSH QTI QTB QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu QD0 QX7 Q9u QawX Qaxd Qaxe Q7Y QaEd QaE5 QsU QMh QQi QVB QVQ QSe QarM QSu QVa QUA QWf QYs QaDh QaE1 QGn QPf Qaxf Qaxg Q1K Qaqj Qa2b QaE2 Q3x QaE3 QaER QaES Qa0L QaET Qaxh Qaxi Qaxk QaY2 QaY3 QaY4 QaCE QarV Ql7 Qatr QauA Q7c Qacp Qaql Qaqm Q6E Qarv Qass Qau8 Qau9 Qast Qary Qard Qaru Qarr Qarz Qare QaYI QZW Qg5 QRN Qh0 QVZ QJO Q78 Qa0a Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qa11 Qa0W QaHm Qp5 Q79 Q8U Q8t Q4Z Q8V QaNl Qaap Qart Qars Q2M Qarx Qark Qarj Qaro Qarp Qaqh Qarq QaeL QabV QSl Q3G QVz Qabb Qabf Qabc QQc QQA QSd QIp Qr5 QQ6 QaAq QaAy QaJU QaJd QaJb QaJe QaJf QaJg QaJi QaAw QaJh QaAt QaJl QaJm QaJn QaJt QaZQ QaJq QaJk QaZR QaZS QaZT QaJo QaJr QaZV QaZU QaZW Qaat Qaav Qaaw QaZp QaZk QaZd QaZg Qaax QaJV Qaay Qaaz Qab2 QaXH QTd QDX QJy QaXz Qah7 Qaxl Qaxm Qaxn Qaxp Qaxr Qaxo Qaxs QaNK Qanr QaXX Q7Z QaWx Qaxu Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QlZ Qay2 Qay3 Qay4 Qay5 Qay6.
Import words alignment.
Import QBG QQe Qaxj Qcgf QchB QchC QchE QchD QchF QchM QchA Qcnk Qcnl.
Import Base.
Import Qb7l Qys QYk Qb7D Qb7d Qb7f Qb7B Q8G Qc5a Qb5W Qb4Z Qb81 QiG Qay8 Qay7 Qay9 Qb4j Qc5b Qc30 Qb80 Qavd Qce6 Qb0X QceC QceF QceG QcpH QuA Qcp4 QcpG Qce7 QceQ Q7d Qahn Qany Qane Q6r Q59 Q6L Qabp Q70 Qac2 Q6W Q6s QXv QacV QtA Qace QaiV Qayj QaiU QaiR QaiS QVN Qayi QavT Qacf Qayk Qayl Qaym Qabs QKN Q9b Qacg Q8u Qacu Qayn Qayo Qayp Qayq Qauy Qav2 QYi Q6H Qaz2 QazI QazJ QazK QanC QFu QazO Qlx Q5C Qb0N Qb0O Q6c Q8M QaiJ QaiK QaRa QaRb Qb0Q Qgy Qtl QZB QZP QzF QaF2 Q2q QV1 QCb Qaan Q52 Qac3 Q85 QAk QaNW QaNX Qxx Qabr QaNU QUh Q4Q QaNb Qb0R QaY9 QHX Q1U QLV QaYC QaYF Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS QQK QxR Qb0W Qac4 QEx Qpc QPV QaF1 QaF0 QMQ Q50 Qabq QaKS QaN7 QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QaRH QaRe QaYD Q28 Qabo Q0C Qv6 Qy8 Qrj Qvi QEi QzH QrU QF0 QBJ Qzp QDG QB7 QEt Q41 QXB QXj QKc Q3y QGa QIZ QaY5 QaY6 QaY7 QNT QK5 QOh QHm QcSe QcSm QQC QOD QPv QCB QLW QGu QxH Qym QA4 QBY Qvb QFI QcSl QcSn Qb0b Q0x Qb0Z QcSo Q7s QcSw Qjp QB1 QjF Qky QD9 QSV Qyp QZ6 QvW Qjz QVF QcSx QcSy QcSz QcT5 QYU QbnP Q5P QcSp QbnD QlS Qp6 QcT9 QcT6 QcTA QYY QcTF QTL QZG QNN Q4v QmQ QMt QN6 Qb0Y QcZw Qcal Qvf QuS Qcam Q8A Q5U QcbU QcbT QcbS QcbJ QcbK QcZz QcbX QcbW QcbR Qwz QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 Q5E Q8N Qca9 QcTb Qcbe Qcbb Qcbc Qcbd Qcbg Qcc4 QcZM QccB Q6Q Qcc6 QcZS QccC QccW QccV Qccg Qccp Qcd6 Qca3 QcaB Q80 Qca7 Qcd7 Qcaj QcYv QYw QYl QcTZ Qu5 QcP7 QJL QMs QOq Qw3 Qg2 QPW QJm Q1t QbNv Qxv QQ1 Q9P QbM4 Q6f Qi0 QZp QPQ QCZ Q7r Q9O Qm5 Q43 QdC Q1Y Qn5 Q95 QzQ QAZ QQd Q4w QXI QbDU QbAX QbAU QbAW Q1j QYG QW1 Q8X QbQ0 QMi Q8o QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QR7 QbPv QbPw QbPx QbPy QbPz QNz Q6g QDl Q14 Q2g QVu QbDl QGX QHE QNk QLg QHF QOX Q4h QVP QAO Q83 QBh QTP QBl QbDc QCU Q3p QbDd QbDe QbDf QQ5 QbDg QbDj Q0t QbPU QGd QbPj Q7n QbQ1 Q2D QbPZ QbPa QbPb QbPY QrW QbQ2 QZs QX5 Q0c QXw QKd QCM QtK QYa Q94 QJx QBc QJs QQv Qw7 QqG QNJ QNZ Q8I Q2E QMZ QJg QkK QIY QFV QlQ Qec QLE Qfi QyX QoA Qo8 Qsg QsR Qqd Qoe QO7 QVH QBF Q9t QUJ QDU Q9W QQo Q7a Qb9c Qb9a Qb9b Qb9h Q7f QBX Qmt QiO QqV Qyj Qks Qrl QB6 Qth QuB QC3 QDj QnT QCz Qqi QtM QEK QDQ QCL Qo1 QwR QCT QDI QDE Qfh QF3 QBt QGY QHk QHc Qxy QHd QjI Qf1 QBP Qpa Qk7 QE0 Qpg QEk QAs QE1 QK6 QHu QM1 Q3H QOI QFm Q0B QrO Qq4 Qnd Qyr QvD QlY QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO QcB Q1F Q67 QUR QtN QbM QfN QBO QcT Qsz Qxs QoP Q5Y QaF4 QV2 Q8a QjU Quc QeY Qzz Qvy MessageFields QNs QWv QIW QJz QOt QVO Qy2 QDO QDT Qae3 QZ1 Qxp Q4N QGF QSD QSg QJ9 QHL QTR QNC QC2 QPT QNR QxX QI8 QbQ3 QxD QVi QVv QbQ4 Q9J Q9K QMT Q9Y QRU QWe Qb3x Qb3y Qvd QbCX QR8 Qes QwS QI0 QI2 QIA QKT QKl QlM QYr Q0M Q1b Qact QQV Qzq QT8 QCq QbQ5 QbQ6 QCx QbQ7 QbQ8 QbQ9 QbQA QbQB QbQC QbQD QVj QC5 QEN QTy QKF QagN QaqQ QaqS QadR QadQ Qa9P Qx9 QW2 QV5 QIT QpL QPz QJw QNw QbRJ QBx QbRK QAP QaKA QDn QYC Qk5 QQJ QFf Q1I Q3f Q0L QQp Q2Z QOV Q3I Q2f QYT QYE QBW QwF Qsk Qx3 QG3 Qvz Qto QCo QCp QFH QGK Qju Qyi QGW QIN QzM QxC QqB Qw2 Qq5 QD5 Q0w QNd Q2V QJ2 QLs Q3o QTt QnO Q36 QZb Q3O QyQ Q0k Q4l QYV QLN QT5 QDA QLO Q2l QQR QSA QmH QVr QVA QSJ QVI QSC QAF QBe Qt2 QBs QuG Q8s QlT Qrk QXM QYX QAw Qqn QH8 Qaya QaMh QWx QTn QakK QRG Q9L QSN QsL Qzh QbDZ QbbU Qwc QbNo Qbrd Qbfx QbiG QU4 QUG QQ4 Qbre Q8W Qbrt QEM QbA3 QbA0 QzS QAT Q87 QRV Q2k Qs5 QiJ Q9m Q3X QbQl QLT QKv QkL QAa QC1 QzI QZY Qwd Qkd Qqv QW6 Q46 Qr1 QwN Qwk QKY QVo QBo Qj2 QtV Quh QUU Qwo Q1Z QRZ Qyw Qyh QVG QP7 QpY Qpi Qnm QgB Q4S QrR QpP Qsi QeI Qgl Ql9 QkC QVx Qjh Qfa Qjt QjX QZm QGf QGC QUf QLP Q1P Q47 Q48 Qm9 Qxu QP3 QZL QzT QRe QMD QUB Q5w Qbrq Q8Q QVb QbQP Qa9c Qbri Qyk Q2w QAo Qbrj Qvo QGD QGh QVy QL5 QV3 QWd QAl QyE QXk Qe9 Qmi QNF QJ6 QyM Qn3 QXd Q5z QrE QSW QPP QTo QTu QFj Qga QC0 Q2d Qaad QMr Qof QPk QZ8 Qt4 QCe Qpm Qabx QWJ QqE Qly QhO QAI Q68 Qacy Q7U QUS Qcd9 Qb8a QcdA Qb8Z QbQO Ql8 Q7R Q6C Q19 Qbg2 Qbrv Qbrk Qbrl Qui QJv Qbrf Qbrg Qbfy Q8Z QbiE QU6 Q96 QfQ QnW QJE QbQz QNY Qb9u QVl QcZe QcZf QcZd QcZi QQ3 QoT Qxb QUT QbbT Qbru Qbrh QcZj Qbfz QcQj QbQE Q7h Q5v Qb6 QHf QcZg QcQ9 Q7j QcQX QcQa Q8O QcQA Q23 QRr Qku Q4z QQX Q8z QZI Q74 QpQ QDg QoF Qb5F Q9M QO9 QgQ QYh Q42 Q9v Qb5G Qb5H QbDB Q6h Q8H Q5L Qe2 Qrn QnZ QF9 Qnz QId Qpq Qw4 Q73 QzX Qmu QiL Q9Z Q7w Q0s Q5R Q9e QP2 QoD.
Import QOw Q90 QbQX Q7S Q7z QAv Q91 Q76 Q86 QMF QhC QQ9 QbQY QQz QPa QSO QDC QBr Qql QRa QFp Qmd Qi3 QfE QIj QkP Qc0 Qlv Qf5 QjV QeF Qki Qka QkX QdZ QiX Quq Qqe Qum RunInvCont Qot Qux Qh7 Qtw QE6 QBS QFC Qfl QH0 QEd QHw QHJ QxS QHR QIi Qzv Qya QzG Qgg QBA QfI QEf QC9 QDr QDJ QyF Qvr Qvg QvC Qvu Quf QsC QAd QmJ QDw QEH Qrh QEu QDW QgP QxK QwY QDB QHz QFn QHD Qtq Qzk QDq QEo QER QHe Qdr Qgd Qs0 Qpb Qpx QkY Qmy QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qv9 QA2 QA5 QEW QGv QGQ LowCells QGU QGV QGw QGB QiZ QFU QG4 QFL QiV QA9 QHv QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg QgK Qfc Qkh QG7 QE9 Qsh QAR QCi Qtx Qqq QD1 QFd QsO QsG QAD QDk QuU QCn QCP Qwt QDa QH4 QgN Qu7 QH5 Qob QHA Qwr Qh2 QH3 QIF QIQ QIC QJI QKg QI5 QJT QJV QKh QJW QKr Qm2 QKz QJU QKf QKn Qmv QJG QJF QKe QiW Qik QbH Qkl QIB QeM QnP Qiy Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QdP Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll Qy4 QjL Qxe Qx6 QfR QyB QxU Qy6 QzU QAE QIJ QIO QIV QkU QIP QJn QKo QJY QKx QgE Qfe Qc5 QcH QlW Qfn Qhi Qnh QoL QoV QiY QmS QkR QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QJo QIR Qqj QKt QfK Qyv Qua QKW QJZ QJf QIt QIb QHC QGP QHY QtQ QoM QFM QBV QBw QIa Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QjC QKX Qws QlD QvQ Qsb QA3 QDH QDY QDZ QD8 QDy QDz QK4 Qyl QxM Qxj QuX QGj QLd QKQ Qqp Qow QqO QKA QEZ QGJ QKu QLl QxV QIv QoJ QCA QGk QG9 QHK Qnq QvF QDM QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect QLm QLe QJQ QpI QrB Qxg QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QAf QLh QLp QJ0 QLw QE5 QLA QLq Qkw Qph Qs1 Qnl QlC QqF QA1 Qi6 QdI Qj0 Qcd QpB Qsq QES QLr QGZ QGc QAS QIS QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw Qvl QCy Qn6 FirstDirectRows QvR QmI QgH QNB QJa QNf QHZ QKw QKm QKU QI4 Qxm QEY Qcp QMj QJS Qi5 QFw QHl QEg QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ QNo QGS QOu QGl QLu QFF QIf Qp2 QMU QOo QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QOK QPs QIu QtH QOY Ql5 Qo0 Qkt QQf QPx QPg QPd Qt6 Quo QQj QBg QKR QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qbu QcR QdN Qe0 QOP Qbo Qhy QGE QBq QkM Q5B Qkz Qgk Qei QHa QbU QdL Qi7 Qjx QgA Qlk Qa2 QcS Q9k Qom Qmk QCW QuW Q8b QeP QxO QakY Qmf QaDM QcJ QcX QDb Q6A QTD QbE5 QbQb Qo3 SiteEm Qr0 QsF Qix Qkp QkV Qmz Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qtr QsN Qtj Qm8 CoreSites3 QaY QqX Qd0 QsA Ql3 Qy1 Qy9 QoZ Qoj QiF QxP QCQ Qq6 QgC Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr QbQa QBu QNS QPY Qv3 QpU SiteTracker QbQJ Qcx QcY QWy QIe QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QvL QbQi QbQj QGi Qrq QbQk QbQm QmG Qzg QPR QbQn Qyx QbQZ QkW QIl QdV QHQ Qrg Qwj Qtm Qk3 Qcl QcP Qrv QPM QQh QhF QAJ QDx Qfw Qc8 Qsa Q77 Qbg Qbn QOx QHM Q5u Q6B QbM2 QbK8 QbQo QX0 QbQq QbQr QbQt Q2W Qu1 Qns Qdm QpK Qqa QkA QP1 Qyu QaJu QlL Qvt Qpj QLf QLb QpR Qxw QLS Qmn Qpw Qkr QbB QLJ QdU QxW Qx5 Qgw QET QN8 QbD Qpz Qbt QbX Qrx QDm Qkf QSk QCO QadL Qja Qde QbJ Qe5 QnJ Qje Qeh Qpy Qy7 QL2 Qa0 QN9 QmY QIq QY0 QlJ QqJ QwG Qkx QBK QaMf QxF QbQu QN4 QXc QqD QyS Qjr QzE QFz Qxd QtW QJK QtU QJA QZ5 QzV Qwe Q3g QbKp QjO QRo Q6j QcdB QcdC Qh5 QpS Qf9 Qi1 QbrK QcZ QxY QbrL Qqz Qap Qqy Qgq QbrM Q49 QHt Q0u QZK QrM QbY Qc7 Qci QdM Qd5 Qcc QjA QlN QjW QmZ QqP Qiz QoB Qrd QbG QaU QbS QnA Qdj Qk1 Qbl QgI Qpv Qj8 QdG QpW QqU Qeg Qj4 Qmh Qil Qb4 QmL Qd3 QkT Qp7 QlO Qgx QjG Qq1 QjM Qi8 QtP Qta Que QvH Qu9 QpF Quj Qvn Qve QtY QvK QvM QvO Qre Qq8 QsZ Qsf QsM QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 Qbk Qnu Qcw Qlw QoU Qk9 QdE Qb0 QkJ Qd2 Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qmj Qrb Qoo Qps Qro QiM Qqf Qfq Qr2 Qoc QbZ QiR Qjc QmP Qmp Qko QfS QsI QnE Qnc QtR QoH Qn4 Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm QqY Qe7 Qh4 QkD QvX QvY QBb QkQ QkF QmO Qul Qvp Qjd Qte QuH Qb5i Qzu QPI Qet QjB Qch Qjv Qjj QxT Qv5 Qia Qwm QjE QwX Qqu QvN QmX Qt3 Qh9 Q66 QCj QqZ Qcdk QQN QCR QOe QcJa QcJT Qcdu Qcdm Qyb Qi4 QHo Q0J QrN QgS Qv7 Q4a Qco0 Qco1 Qco2 Qco3 Qwn Qco4 Qco5 Qkv Qcnz Q33 Qco6 QGy QHp QcYa QbK QpG QON Qey QfL QiE Qb5 Qhr Qdz QhU QaJ FrameIterationWork Qba QoG Qa1 Qcg Qcr Qej Qer QdF QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 QkG Qct Qcu QtS QeX Qsy Qra QrY QrS Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW QKC Qoq QJd QsJ QvZ Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ Qlc QMv QdY QcZJ QbV QcVK QtC QZe QeN QjT Qcv Qiq QoR Qwf Qlz QrJ Qm4 Qid QrC BBCopy QeZ Qr6 Qln QuZ QrA QjD QfP QgR Qbx Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw QcM Qkq QkO Qwb Qv0 Qwi QuI Quv Qup Qus QBT Qanx Q5j Q6R Qie Qj3 QkN QcN QhQ QMu Q9w Qgo Qcd8 QRI QLK.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbXK QcBt Qc2z QTZ QbWe QcdD QJp QpT Qur QIL QcHI QWS QMy QpE QoO Qqt QXD QcHL QcHP QSM Q81 Qc2y Q4F QGe QcHD QlA Qcdv QiB QHr Qzw Qcdz Qcdy QXW Qcb Q7C QcC6 QUW QmU QT9 QcoJ Q5F Q6S QNx QcoK QcoL QcoM QkI Qjw QE3 Q1e QUK Qew Q0S QMm Qvj Q0i Q1g QTx Q1h QOE QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qzn QtD Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX Q22 QiN Qbc Qbv QaZ QaT QaB Qb7 QgG QKB QeH QHq QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QL7 Q0G QtE Q0r QZF QRq Q0X QWW QWK Q0l QNl Q1v Q0W Qii Q1M QWh QeR QvV Qq9 QbW Qam QcA QaM QaV QeC Qd7 Qq7 QPH Qbm Qda Qbj Qex Qdw Qlo QaP Qud Qca Qmr Qc2 QdQ QjR Qay QDP Qdc Qb1 QaH QgU QaD Qcq QhH QXg QoY Qru QbQ QdD QJi Qa7 Qn7 Qcm Qbs Qjg QvP QpD QaS Qco QuR Q1N Q12 QlU Qbi Q0P Qez Qr7 QPC QY3 Q0Q QeQ QjS Qdu QYy Qig Q15 Qgr QQu QRj Q1B QVV QPp QQH QYz Q3r Q3Q Q4m QBE QtJ Q4C Qjs QnF Qk4 Qq2 Qib QS3 Qce3 QLD QZ3 QaK QaF QwI QcoQ Qb1N QBL QND QcoR Q1C QRp Qcov Qu2 Qcop Qcu9 QcsJ QcH4 Qdt QLL Qc5Z Qcu2 Q62.
Import panProps.
Import QXV QB8 QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF QEE QnM Qfd Qhz QkS Qep QFR QOr QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QWr QYm QYn Qcj QMo QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT QTT QHn QXU QYc QSi QNc Qbq Qb9 QaI QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v QSb Q2G Q2t QwC Qdh Qcge Qcgg QWP Q99 QK0 QcnX Qad Qcn Qab Qne Qb8x Qcni Qcnd Qcnf Q3i QchK QchI QchH Q97 QTH QrD Qcnj QYo QaW QPm Qc8y Qcan Q29 Qmm Q4n QchT Qvm QfM Qbf QQw QgF Qtz QfO QAM QDu Q8p QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 Qu6 QIk QaR QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qkm QaQ Qbd Q9G QCJ QeT QMH Qsj Qls QPo QWB QMJ QUC QyY Qax Qcnm.
Import QA6 Qcnn Q2Y Qcnr QcnT Qc5C Qaw9 QgT Qvv QcnU QcnW Qav QiT Qd3Q Qd3R Qd3U Q7k QdBI QdBJ Qd3T Q64 QaiD QW9 QcuG Qj6 QcpI Qtt QTK Qdp Qlg QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutExtTarget.
Import QHy.OpusSystemCutEntry.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qbx Qkm QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Q29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qlg Qcu QtD Qcnm Q2Y Qcop Q64 Qad QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6 QchU Qcha Qchb Qc8j QcM Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae Qchm Qchl QTH QBT QfM QgT QnM QMJ Qtz Qcmv Qcnk Qcnl QcsB QcoT QcoU QcoV QcsC QcsG Qib Qpf QgF QO2 QEI QcsH QaX Qbw QbT Qb2 Qbz Qb5k QhQ QmA QiL Qchj QcsI QcsJ QcuA Qcu9 Qcnu QcoR QND QdBJ QcuB.
Import QHy.OpusSystemCutRun.
Import QHy.OpusSystemCutLate.
Import QHy.OpusSystemCutBind.
Import QdBN.OpusSystemCutAreaPublication.
Import QdBO.OpusSystemCutLaterReady.
Import QdBP.OpusSystemCutHistoryDriverTables.
Import QdBP.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qc31 QEd QEI QeS Qb4j Qb7o Qaxm QzK Qbp9 Qfo.
Import QdBP.OpusSystemCutFirstScan.
Import QdBP.OpusSystemCutFirstSeed.
Import QdBP.OpusSystemCutFirstMark.
Import QHy.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdK5 QdK6 QdK7.
 
Lemma Ykf6 input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YfQ start(lower+1+1) ->lower+1+1<=clock inc ->YjqF start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfb inc/\Ykf3 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(YaE _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ylg body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjqD sys inc _(proj1 Ms)Late).
destruct(YjqC input ctxt s0 k(lower+1)D U2 P2(Yy1 input ctxt s0 k(lower+1)D U P Seeds)Txs
sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YfH start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaV b body sys).
{ destruct Target as(target&Target);destruct(YdbC input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YfH start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YJA start sys bs arr M(Yae _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:YEK sys)by exact(Yj5P input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Ykf4 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YGo sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma Ykf7 input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->lower+1+1<=clock inc ->YjqG start inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfb inc/\Ykf3 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yl sys=Yl b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Ylg body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhp5 input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qca.YyU b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdW start sys bs arr).
{ change(YdW start(Yl sys)bs arr);rewrite Fr.
exact(YiOH input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(Yef0 input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YfH start b b2(proj1 M)Rb B2)as<-.
pose proof(Yal _ _(proj1 Qc9.block_pointer_after_init)YaV b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YfH start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj1g input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:YEK sys).
{ apply(Yhrq input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YfH start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,YaC sys w q ->forall c l,YZ q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YfH start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(YaC(Yl sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Ya8 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yj b ws 32=Word(Yx q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:Ysf sys bs).
{ destruct(YczG input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(YfH start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(Ysf(Yl sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yf1A input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(YfH start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->initialized_builder_tables sys lo key YvS).
{ intros key K;change(FLOOKUP(globals(Yl sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yl sys)lo buf YvS);rewrite Fr,<-F1;exact Slab. }
destruct(Ykf5 input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed
LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YGo sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists sys,o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
Theorem Ykf8 input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YfQ start(lower+1+1) ->reached QG.entry_call start Yfb inc ->lower+1+1<=clock inc ->exists sys out packet bs pl rows n bo arr,reached QG.entry_call start Yas out/\reached Yas out body sys/\
reached body sys Yfb inc/\Ykf3 start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs At Time.
destruct(YjqJ input ctxt s0 k(lower+1)inc D U P At ltac:(lia))as[First|Later].
- exact(Ykf7 input ctxt s0 k lower inc D U P Seeds Time First).
- exact(Ykf6 input ctxt s0 k lower inc D U P Seeds Txs Time Later).
Qed.
End QdK8.
Module QdK9.
Import Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz QYo QcnS QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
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
Import QXV.
Import Qij Qag QB8.
Import QWB QYZ QkB QN5 QVJ QW7 Qd8 QtL QeJ QcF.
Import QEE QbA Qdh Qfd Qhz QkS Qep QwC QrD QFR.
Import QbT QsD Qd6 Qcz Qb8 Qqw Qfm QQt QQl QuM QBH QsS QYx QPo Qpr Qxq QMP Qnp QzL QcI Qpf QwL Qj7 QdW QpA QOG QC8 QrI QBN QXh QVU QzW Qr4 QBn QjH QE4 Qyc QbP QOS Qby QWr Qea QYm QYn QyD QzK Qa3 QEI Qcj.
Import QMJ QUC QVK QHB QWZ Qm0 QXL QWi QSQ QS2 QWz QUp QVT.
Import QaA Qpp QTT QHn QeE Qar QXU QA8 QgV QbF Qan QIM QgT QfG Qx2 QCs Qyz Qa6 QmA Qai QGx QAx QYc QHg QaR QG Qaz Qvx Qu4 QsT QwU QdX QSi QLZ QNc Qbd Qbq Qb9 Qas QaQ QaI QU Qae QVW QZn Qbh Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QN QT Qaf QJ Qbt QbX QaP QaT QqF Qck QbN Qay Qap Qaa Qac QdR Qda QyY QeT Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QN5 QrD QVJ QW7 Qd8 Qep QcF.
Import QEE QbA QwC Qfd QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q7K QdD QXz Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa Qac Qb32 QiG Qys Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QyY QeT QR5 QNU QcpL Q7k Qd3S Qcar QLZ QZn QMP QJM QaR Qd3T.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import Qu4 QsT QwU QlZ QgV QdJh Qne Qcnm QdK5 Qck.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys Ybm en ->reached Ybm en YbB b ->Yl b=Yl en ->reached YbB b(While outer_guard Ydk)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydk,first_head)=(None,z) ->lower<=clock z ->reached YbB b YbJ z ->Ykf3 start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources/\
(exists owns,Y7 z bs tx msg fence first owns) /\
forall inner,reached YbJ z Ygm inner ->lower<=clock inner ->
(exists X,YhN inner h0 sources X) /\Ykd z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yze en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YGN b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ypx b _ r p k R Piece);lia. }
pose proof(Yeg b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdK b dir(Ypp Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(YBt b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Y7C item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(Yixp sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdK9.
Module QdKA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX QdJj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Definition Ykf9(p:prog 64):bool:=YJc p.
Example sys_scan_merge_cut:forallb(cut_entry Ykf9 scan_mark Yxl)(functions guestAst)=true/\
Yfc Ykf9 scan_mark Yxl sys_body=true/\
Yfc Ykf9 scan_mark Yxl Ygm=false/\
YeY Ykf9 sys_body=[Yfb;Yfb].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_scan_tail:exists q,Yfb=Seq Ybm q/\excludes_site scan_mark Yxl q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque Ygm Ytg Ydk excludes_site Yfb.
Local Ltac Yh1 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Local Ltac scan_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkfA {F}(sys st:state 64 F):code sys=Yh ->reached sys_body sys Ygm st ->exists inc b first z,reached sys_body sys Yfb inc/\reached Ybm inc YbB b/\
Yl b=Yl inc/\reached YbB b(While outer_guard Ydk)first/\Yl first=Yl b/\
evaluate(While outer_guard Ydk,first)=(None,z) /\reached YbB b YbJ z/\reached YbJ z Ygm st.
Proof.
intros C R;destruct sys_scan_merge_cut as(Closed&Root&Bad&Only);destruct scan_site_marks as(_&N1&N2).
destruct(Yfo _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc4 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yfb)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YP _ _ C _ _ Seen)as Ci.
destruct sys_scan_tail as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaF t0 st q0(none_code _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ygm=Ybm)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaF t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YR8 _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ygm=YbB)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yi guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbB b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yh)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaF _ _ _ Cf scan_loop_scope In5). }
exists inc,b,first,z;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdKA.
Module QdKB.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf Qa4 QeD QaN Qdg Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbN Qbr Qaf QU Qai QbE Qmn Qkr QVy QY QaP QgO QjL Qc8 QL5 QgM QdR QV3 Qck.
Import finite_map.
Import panLang.
Import Qjw Qgg Qc6 Qdn Qjm Qad QZ Qae QWd Qaa Qda.
Import SourceSemantics.
Import QiT QAl Qvg QmJ QaK QcH QyE Qfw Qac Qaj Qav Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 Q7k Q1V QCb QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S Qd3T QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdt Qj6 Qai Qcb Qck QbN QCa Q3S QdK5 QdK8 QdK9 QdKA.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem YkfB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YfQ start(lower+1+1) ->forall sys0 st,reached QG.entry_call start body sys0 ->reached body sys0 Ygm st ->lower+1+1<=clock st ->Ye7s st(strlit "inner")inner_limit.
Proof.
intros D start U P Seeds Txs sys0 st Root0 At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YkfA sys0 st(YP _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z&Route&Build&Frame&Visit&Entry&Loop&Tail&Scan).
assert(Tz:lower+1+1<=clock z)by(pose proof(YaE _ _ _ _ Scan);lia).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3.
destruct(Ykf8 input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached body sys Ybm inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
assert(Tail0:reached YbB b YbJ z)by(exact Tail).
destruct(system_directory input ctxt s0 k sys out inc b fh z packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail0 Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ ToEn(Yn _ _ _ _ _ _ Build Tail0))))as Rz.
destruct(All st Scan ltac:(lia))as((X&Rows) &Snap).
exact(YkaJ start z st bs tx msg fence first owns h0 outer sources X M(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rz Scan))Rz Scan Tabs Dir Rows Snap).
Qed.
End QdKB.
Module QdKC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
End Facts.
End QdKC.
Module QdKD.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM.
Import string.
Import QTO QCt QcL Qx8 QbH Qnx QP6 Qo4 Q4X Q5X QFV Qw9 QxQ Qyn QdJB QdJ7 Qqx QlK QQ0.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdK3.
 
Definition YkfC f n g:=if bool_decide(g=f)then Some n else YQS g.
Definition YkfD m:=YkfC(strlit "process_message_call")m.
Definition YkfE m:=YmC(YkfD m)2(Yi guestFn_process_unchecked_system_transaction).
Definition checked_quote s:=YmC(YkfC(strlit "process_unchecked_system_transaction")s)2(Yi guestFn_process_checked_system_transaction).
Definition YkfF c:=YmC(YkfC(strlit "process_checked_system_transaction")c)2(Yi guestFn_process_general_purpose_requests).
Definition YkfG m:=Yarz(YkfD m)2 Yai.
Definition YkfH:=YmC(YQS)2(Yi guestFn_process_withdrawals).
Definition params_of f:=match FLOOKUP Yh f with Some(ps,_)=>ps|None=>[]end.
Lemma message_decl:FLOOKUP Yh(strlit "process_message_call")=Some(params_of(strlit "process_message_call"),(message_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkfI:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some(params_of(strlit "process_unchecked_system_transaction"),(Yi guestFn_process_unchecked_system_transaction,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkfJ:FLOOKUP Yh(strlit "process_checked_system_transaction")=Some(params_of(strlit "process_checked_system_transaction"),(Yi guestFn_process_checked_system_transaction,One)).
Proof. vm_compute;reflexivity. Qed.
Section Callers.
Local Opaque YmC Yarz YQS Yai.
Lemma put_call {F} root(start:state 64 F)f ps p sh n:YiD root start(YQS) ->FLOOKUP Yh f=Some(ps,(p,sh)) ->Yb2 root start p n ->YiD root start(YkfC f n).
Proof. intros E D B;refine(Yau7 root start(YQS)f ps p sh _ E D _);intros x[= <-];exact B. Qed.
Theorem YkfK m n:Yjx message_body m ->YkfE m=Some n ->phase_ok SystemCall n.
Proof.
intros M Q;refine(YbT _ _ _(Yav _ _ covered_table M));intros input ctxt s0 k[E B].
exact(YW4 _ _ _ 2(put_call _ _ _ _ _ _ m E message_decl B)_ _ Q).
Qed.
Theorem YkfL s c n:phase_ok SystemCall s ->checked_quote s=Some c ->YkfF c=Some n ->phase_ok Requests n.
Proof.
intros S C Q;refine(YbT _ _ _(Yav _ _ covered_table S));intros input ctxt s0 k[E B].
pose proof(YW4 _ _ _ 2(put_call _ _ _ _ _ _ s E YkfI B)_ _ C)as Checked.
exact(YW4 _ _ _ 2(put_call _ _ _ _ _ _ c E YkfJ Checked)_ _ Q).
Qed.
Theorem YkfM m n:Yjx message_body m ->YkfG m=Some n ->phase_ok Transactions(window_rows n).
Proof.
intros M Q;apply YkSu;refine(YbT _ _ _(Yav _ _ covered_table M));intros input ctxt s0 k[E B].
exact(Yas2 _ _ _ 2(put_call _ _ _ _ _ _ m E message_decl B)_ _ Q).
Qed.
Theorem YkfN n:YkfH=Some n ->phase_ok Withdrawals n.
Proof.
intro Q;refine(YbT _ _ _ covered_table);intros input ctxt s0 k E.
exact(YW4 _ _ _ 2 E _ _ Q).
Qed.
End Callers.
 
Record message_phases(m:N):={system_value:N;YkfO:N;requests_value:N;transaction_value:N;system_is:YkfE m=Some system_value;checked_is:checked_quote system_value=Some YkfO;requests_is:YkfF YkfO=Some requests_value;transaction_is:YkfG m=Some transaction_value}.
Definition YkfP:N:=24015625209980529214497412742563129449175827738485726998386733137494583.
Lemma YkfQ:YkfH=Some YkfP.
Proof. vm_compute;reflexivity. Qed.
Theorem YkfR m(v:message_phases m)p:Yjx message_body m ->YJJ p ->YJJ(replaced(replaced(replaced(replaced p Withdrawals YkfP)SystemCall(system_value m v))Requests(requests_value m v))Transactions(window_rows(transaction_value m v))).
Proof.
intros M H;pose proof(YkfK m _ M(system_is m v))as S.
repeat apply YC5;[exact H|exact(YkfN _ YkfQ)|exact S|exact(YkfL _ _ _ S(checked_is m v)(requests_is m v))|exact(YkfM m _ M(transaction_is m v))].
Qed.
Definition YkfS:N:=3584127437694600571362328481884350550381466684440897635980972322822013439564.
Definition rounds_checked:N:=Eval vm_compute in match checked_quote YkfS with Some n=>n|None=>0 end.
Definition YkfT:N:=14336509750778403528315466086350910273118655598771872499537831484679062586762.
Definition YkfU:N:=3584127807734502529026244828249905792543330331787951112586234583404845721946.
Definition YkfV:message_phases Ykej.
Proof. refine(Build_message_phases _ YkfS rounds_checked YkfT YkfU _ _ _ _);vm_compute;reflexivity. Defined.
Theorem YkfW p:YJJ p ->YJJ(replaced(replaced(replaced(replaced p Withdrawals YkfP)SystemCall YkfS)Requests YkfT)Transactions(window_rows YkfU)).
Proof. exact(YkfR _ YkfV p Yken). Qed.
End QdKD.
Module QdKE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ Qat QaE QcS QbM QbR QmB QbH QcB QjZ QAb Qa5h Qau Qa5c Qa5Z Qa5f Q4X Qa5i QFb QT4 Q4e QUy Qi9 QaN QU QaY QaH Qa5b Qa5g QlZ Qtb QgV QDv QE2 QJ Qaa Qtc QDR.
Open Scope N_scope.
Import QdK3 Qqx QdJZ QEw Q8f QdKD QCt.
Local Opaque Yh evaluate.
Import finite_map.
Import QoP QasB QEw Q1n QdJZ.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition YkfX:=Eval vm_compute in match YQS(strlit "merge_tx_into_block")with Some n=>n|None=>0 end.
Definition YkfY:=Eval vm_compute in match YmC YQS 0 Yit with Some n=>n|None=>0 end.
Definition YkfZ:=Eval vm_compute in Ye7r YkfY inner_limit.
Definition Ykfa(n:N) (p:prog 64):option N:=match p with Dec key _ _ _=>if decide(key=strlit "icap")then Some n else None|_=>None end.
Definition Ykfb:=Eval vm_compute in match region_quote(Ykfa YkfZ) (fun _ _=>None)YQS YB2 with Some n=>n|None=>0 end.
Definition Ykfc row limit:=1+(YI Ye85+
(1+(YI Ye86+(1+(Ye81 row limit YB2+YI Ye83))))).
Definition Ykfd:=region_quote(YkZF(Ykfc Ykfb 4194304)) (counted_loop_extra YQS 2)YQS(Yi guestFn_update_builder_from_tx).
Definition Ykfe:=Eval vm_compute in match Ykfd with Some n=>n|None=>0 end.
Definition Ykff:=6+Ykfe+YkfX.
Local Opaque YQS YmC region_quote marked_regions YQS Ykfe YkfX Ykfb YkfZ YkfY YTJ YB2 Yit YkZF Ykfa counted_loop_extra.
Section Merge.
Variables(F:Type) (root:prog 64) (start:state 64 F).
Hypothesis Env:YiD root start YQS.
End Merge.
End QdKE.
Module QdKF.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition Ykfg m f:=if bool_decide(f=strlit "process_message_call")then Some m else if bool_decide(f=strlit "incorporate_tx_into_block")then Some Ykff else YQS f.
Definition Ykfh m:=YmC(Ykfg m)2(Yi guestFn_process_unchecked_system_transaction).
Definition Ykfi m:=Yarz(Ykfg m)2 Yai.
Section Calls.
Local Opaque Ykff Ytg YhS Yai YQS YmC Yarz.
End Calls.
Import Qtu QgS Qoa QcB QdJk FrameIterationWork.
 
Record merge_values(row:N):={message_value:N;merge_system:N;Ykfj:N;merge_requests:N;merge_transaction:N;message_is:YaW(Ybqc(YkSi row YC4))(strlit "process_message_call")=Some message_value;merge_system_is:Ykfh message_value=Some merge_system;merge_checked_is:checked_quote merge_system=Some Ykfj;merge_requests_is:YkfF Ykfj=Some merge_requests;merge_transaction_is:Ykfi message_value=Some merge_transaction}.
Definition Ykfk:N:=4370975787617106891708070726713954379485778114634314636890134713471056380.
Definition Ykfl:N:=4370975787617106891729547938333876570053228516816353720799125714213634800.
Definition Ykan:N:=Eval vm_compute in match checked_quote Ykfl with Some n=>n|None=>0 end.
Definition Ykfm:N:=Eval vm_compute in match YkfF Ykan with Some n=>n|None=>0 end.
Definition YcqW:N:=4371345827519064555645894303889118731916875863869830326061386297045917182.
Definition Ykfn:merge_values YkaT.
Proof. refine(Build_merge_values _ Ykfk Ykfl Ykan Ykfm YcqW _ _ _ _ _);vm_compute;reflexivity. Defined.
End QdKF.
Module QdKG.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QdIv QAG QjZ QbM.
Import string.
Import QTO QCt QcL Qx8 QbH Qnx QP6 Qo4 Q4X Q5X QFV Qw9 QxQ Qyn QdJB QdJ7 Qqx QlK QQ0.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QbR Qat QbM QdK3 QdIr QdIq QdJ3 Qa5d Qa5e.
 
Definition Ykfo:list(mlstring*N):=(strlit "keccak256",YkUy)::(strlit "rlp_write_header",380)::(strlit "htab_set",YkRK)
::(strlit "logs_bloom",YkQz)::(strlit "taylor_exponential",YkTU)::(strlit "u256_div",4380867042020)::(strlit "u256_divmod",4380867041920)::(strlit "secp256k1_recover",261336857795280741362244793799120674793211)::(strlit "rlp_be_len",113)::(strlit "trie_lookup",trie_lookup_price)::Ykep.
Definition params_of f:=match FLOOKUP Yh f with Some(ps,_)=>ps|None=>[]end.
Definition Ykfp c f p:=if bool_decide(f=strlit "encode_logs")then Yat0 8 c p else if bool_decide(f=strlit "tx_put_access_list")then Yat0 24 c p else YmC c 2 p.
Definition Ykfq:list(mlstring*N):=[(strlit "decode_transaction",56341126927409727819568366515079486936941476800433610);
(strlit "decode_transaction_rlp",56341126927409727819568366515079486936941476800433596);
(strlit "decode_authorizations",79966380727048507807425634807718045370740);
(strlit "decode_blob_hashes",3054258610744624021940246236627115);
(strlit "decode_access_list",56341126927329761435787059396517107100725750975129900);
(strlit "tx_list_item",161745781229428);
(strlit "tx_bytes_item",161745781229428);
(strlit "tx_to_item",161745781229441);
(strlit "tx_fixed_bytes",161745781229433);
(strlit "tx_scalar_u256",1199038526536902084653);
(strlit "tx_scalar_word",368935043219972261778);
(strlit "tx_scalar_item",161745781229454);
(strlit "recover_sender_with_chain_id",1298114381719973300028483833144697634445601);
(strlit "sender_address_from_public_key",681693286642822);
(strlit "recover_transaction_public_key",1298114381719973300028483832463004347802665);
(strlit "signature_recovery_parameters",1036777523924692558666239038663883673009332);
(strlit "signing_hash_7702",172796253987448759777706506443980612168120);
(strlit "signing_hash_4844",172796253987448759777706506443980612168120);
(strlit "signing_hash_1559",172796253987448759777706506443980612168120);
(strlit "signing_hash_2930",172796253987448759777706506443980612168120);
(strlit "signing_hash_155",172796253987448759777706506443980612168120);
(strlit "signing_hash_pre155",172796253987448759777706506443980612168120);
(strlit "tx_signing_hash_mode",172796253987448759777706506443980612168115);
(strlit "u256_gt",68);
(strlit "encode_transaction",172796253987448759777706505766113235351024);
(strlit "tx_encode_generic",172796253987448759777706505766113235351020);
(strlit "tx_put_authorizations",81327485976406610513408613272914313339516);
(strlit "tx_put_blob_hashes",70575579410659254111263466258299);
(strlit "tx_put_access_list",91468767940466569802614944235795737719546);
(strlit "tx_put_to",3825909826066);
(strlit "tx_put_u256",1235931856764449784831);
(strlit "u256_to_be_min",1235931852938539958674);
(strlit "u256_limb",34);
(strlit "tx_encode_bound",40084774872170855659456);
(strlit "auth_list_payload_len",34753665834868795242671);
(strlit "auth_payload_len",1734);
(strlit "rlp_word_encoded_len",126);
(strlit "tx_u256_encoded_len",483);
(strlit "u256_byte_length",458);
(strlit "u256_bit_length",450);
(strlit "bit_length64",102);
(strlit "access_list_payload_len",5331109037302060416746);
(strlit "encode_receipt",274406345311735698301715424219036794206129);
(strlit "encode_logs",274406303609888140653926364661332754769251);
(strlit "rlp_finish_list",3825909826175);
(strlit "logs_encoded_bound",553402322211286548471);
(strlit "clear_account_preserving_balance",2187412622648722636570639784758199);
(strlit "compute_contract_address",350488822919677950361);
(strlit "rlp_encode_list_header",384);
(strlit "rlp_encode_bytes",3825909826051);
(strlit "set_account_balance",1093706311324933168738513697032979);
(strlit "increment_nonce",1093706311324933168738513697032984);
(strlit "check_transaction",80812733193883569042116727747028);
(strlit "validate_transaction",1033017669216408418899);
(strlit "calculate_intrinsic_cost",1033017669216408418791);
(strlit "create_ether",1093706311324933168738513697033042);
(strlit "modify_state_commit",1093706311323789467946654542836621);
(strlit "destroy_account",1093706311323789467888845978516799);
(strlit "destroy_storage",1093706311323789467832126087725211);
(strlit "jdel",6337635180394);
(strlit "acct_is_empty",1088673528228);
(strlit "set_account",56719890791579);
(strlit "jset",56719890791569);
(strlit "merge_tx_into_block",17571541114596034638715835984434530063534509034540849);
(strlit "htab_union_into",952555152518169138808732485776159);
(strlit "remove_storage_write",70575579403538810902579167366358);
(strlit "htab_del",1255862677366);
(strlit "add_storage_write",442721967382900997932);
(strlit "ws_storage_root_of",1143700630607164150364);
(strlit "stor_lookup",2511725354439);
(strlit "add_code_change",442721914488920031966);
(strlit "add_nonce_change",719423075594563306181);
(strlit "bal_remove_change",70575579403538810900067442011756);
(strlit "add_balance_change",442721914488920031960);
(strlit "bal_ensure_account",52893980967374);
(strlit "idx_start_account",1143700754289225162560);
(strlit "get_pre_tx_account",1143700683501145116139);
(strlit "ext_code_of",1143700853268117398578);
(strlit "get_code",65234873027958);
(strlit "ws_get_code",2344536205448);
(strlit "get_account",1143700788033244370610);
(strlit "get_account_optional",1143700788033244370478);
(strlit "get_pre_state_account_optional",1143700735139263404694);
(strlit "ws_get_account_optional",1143700630607164150350);
(strlit "decode_account_from_leaf",1143699139850593075372);
(strlit "rlp_item_total",24500330418307569382939775373337541214890);
(strlit "ws_account_leaf",1490756571074873);
(strlit "record_pre_state_read",51638118288557);
(strlit "calculate_blob_gas_price",80812733192315593074064617128665)].
Fixpoint free_layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>match FLOOKUP Yh f with Some(_,(p,_))=>match Ykfp(listed(r++Ykfo))f p with Some m=>m<=?n|None=>false end|None=>false end&&free_layered r end.
Lemma Ykfr:free_layered Ykfq=true.
Proof. vm_compute;reflexivity. Qed.
Section Free.
Context {F:Type}.
Local Abbreviation env_ok:=(@Ydt F).
Lemma Ykfs f n l ps p sh:env_ok(listed l) ->FLOOKUP Yh f=Some(ps,(p,sh)) ->@Yci F YI p n ->env_ok(listed((f,n)::l)).
Proof.
intros E D B g qs q rh m L Q;cbn[listed]in Q;destruct(bool_decide(g=f))eqn:T;[|exact(E _ _ _ _ _ L Q)].
apply bool_decide_spec in T;subst g;rewrite D in L;injection L as _<- _;injection Q as<-;exact B.
Qed.
Lemma Ykft:env_ok(listed Ykep).
Proof. intros f ps p sh n D Q s r t k M E Nt W;exact(Ykev p s f ps p sh n D Q s r t k(reached_root _ _)M E Nt W). Qed.
Lemma recover_checked:FLOOKUP Yh(strlit "secp256k1_recover")=Some(params_of(strlit "secp256k1_recover"),(Yi guestFn_secp256k1_recover,One)) /\
YatW YatS YZB(strlit "secp256k1_recover")=Some 261336857795280741362244793799120674793211.
Proof. split;vm_compute;reflexivity. Qed.
Lemma Ykfu:FLOOKUP Yh(strlit "rlp_be_len")=Some(params_of(strlit "rlp_be_len"),(Yi guestFn_rlp_be_len,One)) /\YaW capped_prices(strlit "rlp_be_len")=Some 113.
Proof. split;vm_compute;reflexivity. Qed.
Lemma Ykfv:FLOOKUP Yh(strlit "logs_bloom")=Some(params_of(strlit "logs_bloom"),(Yi guestFn_logs_bloom,One)) /\
FLOOKUP Yh(strlit "taylor_exponential")=Some(params_of(strlit "taylor_exponential"),(Yi guestFn_taylor_exponential,Comb[One;One;One;One])) /\
FLOOKUP Yh(strlit "u256_div")=Some(params_of(strlit "u256_div"),(Yi guestFn_u256_div,Comb[One;One;One;One])) /\
exists sh,FLOOKUP Yh(strlit "u256_divmod")=Some(params_of(strlit "u256_divmod"),(Yi guestFn_u256_divmod,sh)).
Proof. refine(conj _(conj _(conj _ _)));[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem Ykfw:env_ok(listed Ykfo).
Proof.
destruct recover_checked as(R1&R2);destruct Ykfu as(B1&B2);destruct Ykfv as(L1&T1&D1&sh&M1);unfold Ykfo.
repeat(eapply Ykfs;[|first[exact Ya67|exact YkUz|exact YeK5|exact Ykeu|exact L1|exact T1|exact D1|exact M1|exact R1|exact B1]|]).
all:first[exact Ykft|exact keccak_price|exact YkV0|exact YkRM|exact(YkR0 F)|exact(YkTV F)|exact(YkQp F)|exact(word_work F)
|exact(Yatb _ _ _ _ _ R1 R2)|exact(capped_prices_sound F _ _ _ _ _ B1 B2)|exact(trie_lookup_work F)].
Qed.
Lemma Ykfx c f ps p sh n:env_ok c ->FLOOKUP Yh f=Some(ps,(p,sh)) ->Ykfp c f p=Some n ->@Yci F YI p n.
Proof.
intros E D Q;unfold Ykfp in Q;destruct(bool_decide(f=strlit "encode_logs"))eqn:A.
{ apply bool_decide_spec in A;subst f;rewrite log_decl in D;injection D as _<- _;exact(Yat3 _ _ E Q). }
destruct(bool_decide(f=strlit "tx_put_access_list"))eqn:B.
{ apply bool_decide_spec in B;subst f;rewrite access_decl in D;injection D as _<- _;exact(Yat2 _ _ E Q). }
exact(YaIa c 2 E _ _ Q).
Qed.
Lemma Ykfy l:free_layered l=true ->env_ok(listed(l++Ykfo)).
Proof.
intro L;induction l as[|[f n]r IH];[exact Ykfw|].
cbn[free_layered]in L;apply Bool.andb_true_iff in L as[Q L];specialize(IH L).
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ykfp _ f p)as[m|]eqn:W;[|discriminate Q];apply N.leb_le in Q.
refine(Ykfs f n(r++Ykfo)ps p sh IH D _).
intros s r0 t k M E Nt K;exact(N.le_trans _ _ _(Ykfx _ f ps p sh m IH D W s r0 t k M E Nt K)Q).
Qed.
Theorem YLT:env_ok(listed(Ykfq++Ykfo)).
Proof. exact(Ykfy Ykfq Ykfr). Qed.
End Free.
End QdKG.
Module QdKH.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition restore_list:list(mlstring*N):=[(strlit "htab_set",YkRK);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match YdL(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:YdL(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=27073245761285128199.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbH.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yh(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yi guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yh(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yi guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(Ykfq++Ykfo)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Ydt F(listed restore_list).
Proof.
unfold restore_list;refine(Ykfs _ _ _ _ _ _ _ set_declared YkRM).
refine(Ykfs _ _ _ _ _ _ _ del_declared(YLT _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed YdL YkRK YaW.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YFP,s)=(r,t) ->r<>Some TimeOut ->source_work YI YFP s=Some k ->k<=4+(4+restore_pass)*YD3 s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body(fun st n=>mapped st/\n=YD3 st)restore_pass _(YD3 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Ye8 _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YD3 st).
{ destruct(YapI st v Guard Nz)as(snap&len&S&L&Less);unfold YD3,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yiq journal_body eq_refl(dec_clock st)u _ Run).
+exists(YD3 u);split;[exact(YapJ(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yi guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Yi guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YD3 s.
Proof.
intros M E Good W;change(evaluate(Seq YFP(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFP(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W;destruct(evaluate(YFP,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YD3 s);lia.
- rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YD3 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbH ->YD3 s<=YbH.
Proof. intros N Le;unfold YD3;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->Yb2 QG.entry_call start(Yi guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(Yebf before initial Decl)as(Count&Cap).
destruct(Yeba start(proj1 M)Count)with(p:=Yi guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfJ4 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfIw start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:Yjx(Yi guestFn_state_restore)capped_restore_price.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
End QdKH.
Module QdKI.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd QdIr QdJ5 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition list_table:=header_table|+ (strlit "decode_access_list",records_price) |+ (strlit "decode_blob_hashes",hashes_price) |+ (strlit "decode_authorizations",grants_price).
Definition Ykfz:=List.fold_left YkRc(List.map strlit["decode_transaction_rlp";"decode_transaction"])list_table.
Lemma Ykg0 F:@Ydt F(YaW Ykfz).
Proof.
unfold Ykfz;apply YkRg;unfold list_table.
refine(Ymx _ _ _ _ _ _ _ authorizations_decl(grants_work F)).
refine(Ymx _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
exact(Ymx _ _ _ _ _ _(YkTw F)access_decl(records_work F)).
Qed.
Local Transparent Yh guestAst.
Lemma transaction_decl:YlN(strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)] (Yi guestFn_decode_transaction)One.
Proof. look_up. Qed.
Lemma Ykg1:YlN(strlit "tx_is_blob") [(strlit "tx",One)] (Yi guestFn_tx_is_blob)One.
Proof. look_up. Qed.
Local Opaque Yh guestAst.
Definition Ybql:N:=2736849966716626033607687.
Example YkSl:YaW Ykfz(strlit "decode_transaction")=Some Ybql.
Proof. vm_compute;reflexivity. Qed.
Definition YbKK(vs:list(panSem.v 64)):N:=match vs with[_;_;panSem.Val(Word n)]=>YkPX(w2n n)|_=>0 end.
Lemma Ykg2 F:@spec_ok F(strlit "memeq") (priced YbKK(fun _ _=>True)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkPa eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(YkPZ a b n w kx kr Hx(fun v w' k H=>Hr v w' k H I)).
Qed.
Definition row_specs:specs:=[(strlit "decode_transaction",Ygf Ybql);(strlit "tx_is_blob",Ygf 100);(strlit "memeq",priced YbKK(fun _ _=>True))].
Lemma row_specs_ok F:@specs_ok F row_specs.
Proof.
apply specs_cons;[exact(YxX F _ _ _ _ _ transaction_decl(Ykg0 F _ _ _ _ _ transaction_decl YkSl))|].
apply specs_cons;[eapply(fixed_low F _ _ _ _ _ _ Ykg1);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[apply Ykg2|apply specs_nil].
Qed.
Definition Ykg3:N:=2000.
Definition Ykg4:N:=Ybql+Ykg3*2^63+10000.
Lemma same_known a b:YbKK[a;b;ValWord(n2w 32)]=1820.
Proof. reflexivity. Qed.
Definition Ykg5(E:env)a0(l:env) (_:world) (a:N):Prop:=exists j v,j<2^63/\l=upd(strlit "j") (ValWord(n2w j)) (upd(strlit "k")v E) /\a<=a0+Ykg3*j.
Lemma Ykg6 F:@Yci F YI(snd Yalw)Ykg4.
Proof.
refine(YsU F row_specs 60 _(List.map strlit["i";"k";"nvh";"vh";"txs"])_(row_specs_ok F)_).
intros vs w L;destruct vs as[|i[|k[|nvh[|vh[|txs[|? ?]]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=Ykg4).
assert(Hx:forall k,k<=Ykg4 ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=Ykg4)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=Ykg4)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold Yalw,YDi,guestFn_is_valid_versioned_hashes,row_specs;cbn[Yi body snd].
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,Ykg4 in*;lia).
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>apply(Yfm(Ykg5 E a))end.
{ exists 0;exists k;split;[reflexivity|split;[reflexivity|lia]]. }
intros l u b(j&v&Small& -> &Pay).
assert(Room:b<=Ybql+Ykg3*2^63+5000)by(unfold after in*;change(2^63)with 9223372036854775808 in*;unfold Ykg3 in*;lia).
take Hx;[unfold after,Ykg4 in*;lia| |].
- apply Yvx in G;assert(Vj:w2n(n2w j:word 64)=j)by(apply small_word;unfold wrap;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkQt _ _ G ltac:(rewrite Vj;exact Small))as Next;rewrite Vj in Next.
mwalk;rewrite ?same_known in*;try(apply Hx;unfold after,Ykg4 in*;lia).
eexists(j+1),_;split;[exact Next|split;[rewrite plus_one;reflexivity|unfold after,Ykg3 in*;lia]].
- mwalk;try(apply Hx;unfold after,Ykg4 in*;lia).
Qed.
Definition Ykg7:N:=5356461770901080816666454415547595.
Definition Ykg8:N:=80812733203199172166202781434119.
Example slot_header_checked:YaW Ykfz(strlit "validate_header")=Some Ykg8.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykfz.
Definition Ykg9 f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Ykg7 else if bool_decide(f=strlit "validate_header")then Some Ykg8 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2i f.
Definition YkgA:N:=5437274512607591911302557369678608.
Local Opaque Ykg9.
Local Transparent Ykg9.
Local Opaque Ykg9 YkgA.
Import QhT Qek Qel Qke Qoa Qni.
End QdKI.
Module QdKJ.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QQ QdKF QdKG QlY Qbf Qo4 QbR Qaa Qat QbM QcB QgS Qoa Qtu FrameIterationWork QG.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition full_lookup f:=match listed(Ykfq++Ykfo)f with Some n=>Some n|None=>YQS f end.
Definition YkgB m f:=if bool_decide(f=strlit "process_message_call")then Some m else if bool_decide(f=strlit "incorporate_tx_into_block")then Some Ykff else full_lookup f.
Definition YkgC m:=Yarz(YkgB m)2 Yai.
Definition Yb41 t:=YmC(fun f=>if bool_decide(f=strlit "process_transaction")then Some t else full_lookup f)1 YdB.
Definition loop_price b:=(4+b)*(1+Yahi).
Lemma transaction_decl:FLOOKUP Yh(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yai,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma priced_loop {F} root(start:state 64 F)b:Yb2 root start YdB b ->Yb2 root start Yek(4+loop_price b).
Proof.
intros Price s r t k At M E Good Work.
assert(B:k<=4+(4+b)*(1+Yahg s)).
{ eapply(Ynt YI tx_guard YdB(fun st j=>mapped st/\reached root start Yek st/\j=1+Yahg st)b);
[|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map&Visit& ->)G Nz Tick Step NT.
assert(Row:reached root start YdB(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEu YdB eq_refl _ _ Step).
- exists(1+Yahg u);split;[pose proof(Yahh st u(proj2 Map)Step);lia|].
split;[exact(YQ _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold loop_price;pose proof(Yahj s);nia.
Qed.
Section Full.
Local Opaque Ykff Ytg YhS Yai YdB YQS YmC Yarz Ykfq Ykfo listed.
Lemma full_env {F} root(start:state 64 F):YiD root start YQS ->YiD root start full_lookup.
Proof.
intros E f ps p sh n D Q;unfold full_lookup in Q;destruct(listed _ f)as[m|]eqn:L;[injection Q as<-|exact(E _ _ _ _ _ D Q)].
exact(Ye1 root start _ _(YLT f ps p sh m D L)).
Qed.
End Full.
 
Record round_values(row:N):={round_message:N;round_system:N;YkgD:N;round_requests:N;round_transaction:N;round_iteration:N;round_message_is:YaW(Ybqc(YkSi row YC4))(strlit "process_message_call")=Some round_message;round_system_is:Ykfh round_message=Some round_system;round_checked_is:checked_quote round_system=Some YkgD;round_requests_is:YkfF YkgD=Some round_requests;round_transaction_is:YkgC round_message=Some round_transaction;round_iteration_is:Yb41 round_transaction=Some round_iteration}.
End QdKJ.
Module QdKK.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QQ QdKF QdKG QlY Qbf Qo4 QbR Qaa Qat QbM QcB QgS Qoa FrameIterationWork QG.
Import QdKJ QFT Qx8 Qa5k Qa5l QbH Qa5C QQ0 Qa3S Q67 Qtu.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition YkgE:list(mlstring*N):=(strlit "compute_jumpdests",5856480360445)::(strlit "state_restore",675953420154443502297263307556)::(strlit "frame_open",5856480364847)::Ykfq++Ykfo.
Definition YkgF c f p:=if bool_decide(f=strlit "set_delegation")then match YmC c 2 YEl with Some i=>normal_quote_using(YauP i)c p|None=>None end else YmC c 2 p.
Definition YkgG:list(mlstring*N):=[(strlit "set_delegation",67740600621004221777058060383492414165919374006394);
(strlit "set_code",1093706311324933169474189638170002);
(strlit "acct_copy",3825909825731);
(strlit "get_pre_state_account",1143700735139263404826);
(strlit "acct_empty",122);
(strlit "acct_new",112);
(strlit "charge_gas",33);
(strlit "htab_has",1255862677188);
(strlit "charge_state_gas",82);
(strlit "add_sat",13);
(strlit "account_exists",1143700788033244370489);
(strlit "validate_authorization_checks",1143700853268117398644);
(strlit "is_valid_delegation",36);
(strlit "warm_address",51638118288557);
(strlit "recover_authority",261336857795280741363831215156672179345938);
(strlit "rlp_list_header_len",128);
(strlit "rlp_header_len",126);
(strlit "rlp_put_u256",1235931856764449784831);
(strlit "heap_release",5);
(strlit "heap_mark",2);
(strlit "u256_lt",65);
(strlit "u256_fits_word",15);
(strlit "u256_is_zero",17);
(strlit "htab_new",441);
(strlit "alloc",84);
(strlit "trap_with",26)].
Fixpoint root_layered(l:list(mlstring*N)):bool:=match l with[]=>true|(f,n)::r=>match FLOOKUP Yh f with Some(_,(p,_))=>match YkgF(listed(r++YkgE))f p with Some m=>m<=?n|None=>false end|None=>false end&&root_layered r end.
Definition root_base st dr:list(mlstring*N):=(strlit "frame_start",st)::(strlit "run_frames",dr)::YkgG++YkgE.
Definition YkgH(l:list(mlstring*N))f:=match FLOOKUP Yh f with Some(_,(p,_))=>match YmC(listed l)2 p with Some n=>(f,n)::l|None=>l end|None=>l end.
Definition YkgI:=List.map strlit["htab_get";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_state_gas_used";"is_account_alive";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt";"process_message";"ceil32";"words_of";"create_finish";"process_create_message"].
Definition YkgJ st dr:=List.fold_left YkgH YkgI(root_base st dr).
Definition YkgK st dr:=YmC(listed(YkgJ st dr))2 message_body.
Lemma YkgL:FLOOKUP Yh(strlit "compute_jumpdests")=Some(params_of(strlit "compute_jumpdests"),(Yi guestFn_compute_jumpdests,One)) /\
FLOOKUP Yh(strlit "state_restore")=Some(params_of(strlit "state_restore"),(Yi guestFn_state_restore,One)) /\
FLOOKUP Yh(strlit "frame_open")=Some(params_of(strlit "frame_open"),(Yi guestFn_frame_open,One)) /\
FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)) /\
FLOOKUP Yh(strlit "run_frames")=Some([],(Yi guestFn_run_frames,One)) /\
FLOOKUP Yh(strlit "set_delegation")=Some([],(Yi guestFn_set_delegation,One)).
Proof. refine(conj _(conj _(conj _(conj _(conj _ _)))));vm_compute;reflexivity. Qed.
Lemma YkgM:Yags=5856480360445/\YapV=675953420154443502297263307556.
Proof. split;vm_compute;reflexivity. Qed.
Section Root.
Local Opaque Ykfq Ykfo YkgG listed YmC Yh.
Context {F:Type}.
Lemma YkgN:@Ydt F(listed YkgE).
Proof.
destruct YkgL as(J&R&O&_);destruct YkgM as(Jv&Rv);unfold YkgE.
refine(Ykfs _ _ _ _ _ _(Ykfs _ _ _ _ _ _(Ykfs _ _ _ _ _ _ YLT O _)R _)J _).
- exact(Yagy _ _ _ _ _ O(f_equal snd checked_constructor_prices)).
- rewrite<-Rv;exact YapW.
- rewrite<-Jv;exact Yagt.
Qed.
Variable root:prog 64. Variable start:state 64 F.
End Root.
 
Record start_values(row st:N):={start_message:N;start_system:N;start_checked:N;start_requests:N;start_transaction:N;start_iteration:N;start_message_is:YkgK st(YkSi row YC4)=Some start_message;start_system_is:Ykfh start_message=Some start_system;start_checked_is:checked_quote start_system=Some start_checked;start_requests_is:YkfF start_checked=Some start_requests;start_transaction_is:YkgC start_message=Some start_transaction;start_iteration_is:Yb41 start_transaction=Some start_iteration}.
End QdKK.
Module QeO.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
 
Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaJ low(globals s).
Definition floor_ok(p:prog 64):bool:=YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition owed(r:option(panSem.result 64)) (t:state 64 F):=if resumes r then C*room t else 0.
Definition Yff(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+owed r t<=b+C*room s/\(resumes r=true ->has_heap t).
Definition Yb3 root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Yff s p b.
Lemma YAd(s:state 64 F)hp:FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->room s=1+(w2n Yz-w2n hp).
Proof.
intros H B;unfold room,Ysq;rewrite H.
change(1+(if w2n hp<=?w2n Yz then w2n Yz-w2n hp else 1+w2n Yz)=1+(w2n Yz-w2n hp)).
destruct(N.leb_spec(w2n hp) (w2n Yz));[reflexivity|lia].
Qed.
Lemma YkgO low(s:state 64 F):YaJ low(globals s) ->exists hp:word 64,YaJ(w2n hp)(globals s) /\room s=1+(w2n Yz-w2n hp).
Proof.
intros(hp&H&B);exists hp;split;[exists hp;split;[exact H|lia]|].
rewrite(YAd s hp H(proj2 B));reflexivity.
Qed.
Lemma YkgP hp(t:state 64 F):YaJ hp(globals t) ->room t<=1+(w2n Yz-hp).
Proof.
intros(h&H&B);rewrite(YAd t h H(proj2 B));lia.
Qed.
Lemma YkgQ r:resumes r=true ->Y7z r.
Proof. destruct r as[[]|];cbn;intros;try discriminate;exact I. Qed.
Lemma YgT p(s t:state 64 F)r:floor_ok p=true ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->resumes r=true ->room t<=room s/\has_heap t.
Proof.
intros Ok M(low&H)E R;unfold floor_ok in Ok;apply andb_true_iff in Ok as[Ok No];apply andb_true_iff in Ok as[Marks Pure].
destruct(YkgO low s H)as(hp&Hp& ->).
pose proof(YVC p s t(w2n hp)r(proj1 M)Marks Pure No Hp E(YkgQ r R))as T.
split;[exact(YkgP _ t T)|exists(w2n hp);exact T].
Qed.
Lemma Yyu root(start:state 64 F)p b:floor_ok p=true ->Yb2 root start p b ->Yb3 root start p b.
Proof.
intros Ok B s Re M H r t k E Nt W;pose proof(B s r t k Re M E Nt W)as Le.
split;[|intro R;exact(proj2(YgT p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YgT p s t r Ok M H E R));nia|lia].
Qed.
Lemma Y1W root(start:state 64 F)p a b:Yb3 root start p a ->a<=b ->Yb3 root start p b.
Proof. intros P L s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X&Y);split;[lia|exact Y]. Qed.
Lemma YkgR root(start:state 64 F)p b:Yb3 root start p b ->forall s r t k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k<=b+C*room s.
Proof. intros P s r t k Re M H E Nt W;destruct(P s Re M H r t k E Nt W);lia. Qed.
 
Lemma paid_dec root(start:state 64 F)key sh e q n:Yb3 root start q n ->Yb3 root start(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ya7 in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaL YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Yb3 root start p a ->Yb3 root start q b ->Yb3 root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma YkgS root(start:state 64 F)e p q a b:Yb3 root start p a ->Yb3 root start q b ->Yb3 root start(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite<-?Ya7 in W.
pose proof(reached_child _ _ _ _ _ _ Re(branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaL YI q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaL YI p s)as[j J];rewrite J in W;injection W as<-.
destruct(P s Edge M H _ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YkgT root(start:state 64 F)key sh f args q a b:
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb3 root start body a) ->Yb3 root start q b ->Yb3 root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb3 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed o2 ?w]=>change(owed o2 w)with(owed o2 y)end;nia|exact Y2].
Qed.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _<= ?rhs=>change(l+c*room z<=rhs)end;rewrite ?N.add_0_r;nia.
Lemma paid_call root(start:state 64 F)kind f args a b:
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb3 root start body a) ->Yhm(panLang.Call kind f args)=true ->
(forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->Yb3 root start h b) ->Yb3 root start(panLang.Call kind f args) (YI(panLang.Call kind f args)+(a+b)).
Proof.
intros P Pure Hd s Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb3 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(called_run kind f args s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YI(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yhm in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayz]in D;apply bool_decide_spec in D;congruence. }
destruct(YkgO low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed _ ?u]=>assert(Au:YaJ(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkgP _ u Au)as Ru end.
split;[cbn[owed resumes];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;try solve[injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(bool_decide(eid=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in W;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as[T1 V];apply bool_decide_spec in T1.
rewrite<-?Ya7 in W.
lazymatch type of E with evaluate(_,?entry)=_=>destruct(YaL YI handler entry)as[h Hw];destruct(Hd _ _ _ _ eq_refl entry(reached_child _ _ _ _ _ _ Re(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))Mz(Y eq_refl)_ _ h E good Hw)as(X2&Y2);change(room entry)with(room z)in X2;change(source_work YI handler entry)with(source_work YI handler entry)in W;rewrite Hw in W end.
injection W as<-;split;[nia|exact Y2].
Qed.
 
Theorem paid_rounds root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)price:Yb3 root start body price ->
(forall s n v r u,reached root start(While g body)s ->mapped s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>exists m,m<n/\inv u m|_=>0<n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yff s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
intros Pay step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ _ Re M I G Nz ltac:(lia)B nt)as next.
destruct(YaL YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next);destruct(YaL YI(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
 
Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Fixpoint uses(p:prog 64):bool:=match p with|Seq a b|If _ a b=>uses a||uses b|Dec _ _ _ b|While _ b=>uses b|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>uses b end|panLang.Call kind f _=>match rate f with Some _=>true|None=>match kind with Some(_,Some(_,(_,h)))=>uses h|_=>false end end|_=>false end.
Definition YkgU f:option N:=match rate f with Some n=>Some n|None=>match FLOOKUP Yh f with Some(_,(b,_))=>if floor_ok b then prices f else None|None=>None end end.
Definition plus(a b:option N):option N:=match a,b with Some x,Some y=>Some(x+y)|_,_=>None end.
Fixpoint rate_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if uses p then match p with|Seq a b=>plus(Some 1) (plus(rate_quote fuel a) (rate_quote fuel b))
|If _ a b=>match rate_quote fuel a,rate_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YI p)) (rate_quote fuel b)
|DecCall _ _ f _ b=>plus(Some(YI p)) (plus(YkgU f) (rate_quote fuel b))
|panLang.Call kind f _=>if Yhm p then plus(Some(YI p)) (plus(YkgU f)match kind with Some(_,Some(_,(_,h)))=>rate_quote fuel h|_=>Some 0 end)else None|_=>None end
else if floor_ok p then plain p else None end.
Lemma YhD a b n:plus a b=Some n ->exists x y,a=Some x/\b=Some y/\n=x+y.
Proof. destruct a as[x|],b as[y|];cbn;intro H;try discriminate;injection H as<-;eauto. Qed.
Variables(root:prog 64) (start:state 64 F).
Variable YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Variable YL7:YiD root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yh f=Some(ps,(body,rt)) ->rate f=Some n ->Yb3 root start body n.
Lemma Y03 f n:YkgU f=Some n ->forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb3 root start body n.
Proof.
unfold YkgU;intros Q ps body rt D;destruct(rate f)as[x|]eqn:R;[injection Q as<-;exact(rate_ok f ps body rt x D R)|].
rewrite D in Q;destruct(floor_ok body)eqn:Fl;[|discriminate Q];exact(Yyu root start body n Fl(YL7 f ps body rt n D Q)).
Qed.
Theorem YkgV fuel:forall p n,rate_quote fuel p=Some n ->Yb3 root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[rate_quote]in Q].
destruct(uses p);[|destruct(floor_ok p)eqn:Fl;[exact(Yyu root start p n Fl(YP0 p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YhD in Q as(x&y& [= <-] &Q& ->);exact(paid_dec _ _ _ _ _ _ _(IH _ _ Q)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->);exact(paid_seq _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(rate_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(rate_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgS _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
refine(paid_call _ _ _ _ _ _ _(Y03 _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
exact(YkgT _ _ _ _ _ _ _ _ _(Y03 _ _ Qa) (IH _ _ Qb)).
Qed.
End Quote.
End Rate.
End QeO.
Module QdKL.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
 
Definition heap_at {F}(s:state 64 F)(h:word 64):=Yo s h/\aligned 3 h/\sourceBase<=w2n h<=w2n Yz.
Definition Yau stride half:=88+(2*half+1)*(stride+40).
Lemma YkgW {F}(s t:state 64 F)h:globals s=globals t ->heap_at s h ->heap_at t h.
Proof. intros E(H&R);split;[unfold Yo in*;rewrite<-E;exact H|exact R]. Qed.
Theorem YkgX {F}(s t:state 64 F)tab size stride half ret:mapped s ->heap_at s tab ->YbnL size stride half=true ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w(2*half)) ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->exists stop,heap_at t stop/\w2n tab+Yau stride half<=w2n stop.
Proof.
intros M(Hp&Al&Low&Hi)Ok Key Cap Run.
destruct(Y2j s t tab size stride half ret M Hp Low Hi Al Ok Key Cap Run)as(_&stop&Ptr&A&B&Empty).
apply bool_decide_spec in Ok as(Min&Fit&Str&W&Size).
assert(Raw:w2n(n2w(2*half):word 64)=2*half)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YaaG s t tab _ _ ret(proj1 M)Hp Hi Key Cap ltac:(rewrite Raw;lia)Run)as(_&nodes&order&_&_&_&_&_&_&_&_&Capacity&_).
rewrite Raw,N.max_r in Capacity by lia.
destruct Empty as(ks&ns&ord&h& ((R1&R2&R3) &K1&K2&_) &Header&_&_&_&_&_&End&_).
destruct(Header 80(n2w(2*h))ltac:(tauto))as(_&Cell).
rewrite Cell in Capacity;apply(f_equal(fun v=>match v with panSem.Word w=>w2n w end))in Capacity;cbv beta iota in Capacity.
pose proof(w2n_lt stop)as Bs;rewrite Raw,w2n_n2w,N.mod_small in Capacity by lia.
exists stop;split;[split;[exact Ptr|split;[exact A|lia]]|].
unfold Yau;assert(h=half)by lia;subst h;lia.
Qed.
Definition grows {F} n(p:prog 64):=forall(s t:state 64 F)h ret,mapped s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+n<=w2n h'.
Lemma YkgY:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkgZ {F} n name row q:@grows F n q ->@grows F n(Seq(YbnO name row)q).
Proof.
intros IH s t h ret M H Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Tail).
pose proof(proj2(Ybl _ _ _ _ Write))as G.
exact(IH u t h ret(YQ _ _ _ _ Write M) (YkgW s u h(eq_sym G)H)Tail).
Qed.
Lemma Ykga {F} n name row q:YbnL(record_key_size row)(record_stride row)(record_half row)=true ->
@grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(YbnT name row q).
Proof.
intros Ok IH s t h ret M H Run;unfold YbnT in Run.
destruct(YaD(YbnM(record_key_size row)(record_half row))_ _ _ _ eq_refl Run)as(mid&New&Tail).
destruct(Yc5 s mid(Some(strlit "t"))_ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &E&Frame&Loc).
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkgY in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st)in E end.
destruct(YkgX en fin h _ _ _ v M H Ok eq_refl eq_refl E)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgW fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(YkgZ n name row q IH mid t h1 ret(YQ _ _ _ _ New M)Hm Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma Ykgb {F} n name row q:YbnL(record_key_size row)(record_stride row)(record_half row)=true ->
@grows F n q ->@grows F(Yau(record_stride row)(record_half row)+n)(YbnZ name row q).
Proof.
intros Ok IH s t h ret M H Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&p&ls&sh&v&fin&last&A&L&New&Tail& ->).
cbn[YGU extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkgY in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkgX en fin h _ _ _ v M H Ok eq_refl eq_refl New)as(h1&H1&G1).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in Tail end.
destruct(YkgZ n name row q IH pre last h1 ret(YQ _ _ _ _ New M)H1 Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Lemma Ykgc {F}:@grows F 0 YcEW.
Proof.
intros s t h ret M H Run;exists h;split;[|lia].
destruct(YaD(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
destruct H as(P&R);split;[|exact R].
change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0)))(strlit "heap_ptr")=Some(ValWord h));rewrite FLOOKUP_UPDATE;exact P.
Qed.
Theorem Ykgd {F}:@grows F 21928 YcEX.
Proof.
change 21928 with(Yau 24 32+(Yau 24 32+(Yau 56 32+(Yau 24 8+(Yau 56 8+(Yau 32 8+(Yau 24 8+(Yau 56 8+0)))))))).
unfold YcEX,tx_rows;cbn[fold_right].
apply(Ykgb _(strlit "ts")(Build_record_table 8 20 24 32));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 16 20 24 32));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 24 52 56 32));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 32 20 24 8));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 40 52 56 8));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 48 32 32 8));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 56 20 24 8));[vm_compute;reflexivity|].
apply(Ykga _(strlit "ts")(Build_record_table 64 52 56 8));[vm_compute;reflexivity|].
apply Ykgc.
Qed.
 
Definition Ykge(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Theorem Ykgf {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->reached QG.entry_call start YdB u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkO Ykge start u YdB lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Ykgg:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)).
Proof. vm_compute;reflexivity. Qed.
Definition row_bytes:=22000.
Theorem Ykgh {F}(s t:state 64 F)h fp sp ret:mapped s ->YaK s h fp sp ->Ybz h fp sp ->evaluate(Yi guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->exists h',heap_at t h' /\w2n h+row_bytes<=w2n h'.
Proof.
intros M Ptr O E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[panLang.Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDJ,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD first YbDJ s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(YzZ _ _ _ _(dec_clock s)z h fp sp v(proj1 M)Ptr O L Call)as(-> &Room&Q&Ok&Mem).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Pb:YaK bound(Yab h(n2w 72))fp sp)by(apply(YbDI(set_locals(locals s)z)ts_key(ValWord h));[discriminate|discriminate|discriminate|exact Q]).
change(w2n(n2w 72:word 64))with 72 in Room.
rewrite tx_initializer_shape in Finish.
destruct(YcO _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&G).
destruct Pb as(Heap&_);destruct Ok as(Low&Limit&_&_&_&A&_).
assert(Hm:heap_at mid(Yab h(n2w 72))).
{ split;[unfold Yo;rewrite G;exact Heap|split;[exact A|split;[exact Low|exact Limit]]]. }
destruct(Ykgd mid t _ ret(YQ _ _ _ _ Store Mb)Hm Tail)as(h' &H' &Grow).
exists h';split;[exact H'|unfold row_bytes;lia].
Qed.
Theorem body_grows {F}(s t:state 64 F)h fp sp ret:mapped s ->YaK s h fp sp ->Ybz h fp sp ->evaluate(Yai,s)=(Some(panSem.Return ret),t) ->exists h',Yo t h' /\w2n h+row_bytes<=w2n h'<=w2n Yz.
Proof.
intros M Ptr O E.
change(evaluate(Seq Qc2.fresh_tx_call(Ydg false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Qc2.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Yc5 s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),Ykgg in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ykgh en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkgW fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(Yhw(Ydg false)mid t(w2n h1)ret(proj1(YQ _ _ _ _ New M))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h1(conj(proj1 Hm)(conj(N.le_refl _)(proj2(proj2(proj2 Hm))))))Tail)as(h2&H2&G2).
exists h2;split;[exact H2|lia].
Qed.
Definition YQW {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "heap_ptr")with Some(Val(panSem.Word h))=>w2n h|_=>0 end.
Lemma Ykgi {F}(s:state 64 F)h:Yo s h ->YQW s=w2n h.
Proof. unfold Yo,YQW;intros ->;reflexivity. Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YdB st ->evaluate(YdB,st)=(None,u) ->sourceBase<=YQW st/\YQW st+row_bytes<=YQW u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykgf start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yo st h)in Ph.
destruct(YaL YI YdB st)as(k&W).
destruct(Yahd st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
destruct(Yhw(Yi guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkZ2 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows entry z h1 fp2 sp2 rv(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgi _ _ Ph),(Ykgi _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQW s))/row_bytes.
Definition heap_rows:=11439.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/22000);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQW s ->YQW s+row_bytes<=YQW u<=w2n Yz ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQW u)1 22000)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End QdKL.
Module QdKM.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QQ QdKF QdKG QlY Qbf Qo4 QbR Qaa Qat QbM QcB QgS Qoa Qtu FrameIterationWork QG.
Import QdKJ QdKL.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Section Full.
Local Opaque Ykff Ytg YhS Yai YdB YQS YmC Yarz Ykfq Ykfo listed.
End Full.
 
End QdKM.
Module QkE.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4 Qa1 QcS QdKL QdKM Qfg QeO QaS QqO Qau.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition Ykgj C b:=heap_loop_price b+C*2952790018.
Lemma room_cap {F} (s:state 64 F):room s<=2952790018.
Proof. unfold room;pose proof(QeM.Yb6S(globals s));lia. Qed.
Theorem Ykgk {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->Yb3 C QG.entry_call start YdB b ->Yb2 QG.entry_call start Yek(4+Ykgj C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdB u ->has_heap u).
{ intros u Ru;destruct(Ykgf start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yam tx_guard s)eqn:En.
2:{ change Yek with(While tx_guard YdB)in Work;rewrite Ya7 in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Hs:has_heap s).
{ unfold Yam in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
refine(Body(dec_clock s) (reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck))).
intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
destruct(paid_rounds C QG.entry_call start tx_guard YdB(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdB(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEu YdB eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard YdB))with 4 in X.
pose proof(heap_rank_cap s);pose proof(room_cap s).
unfold Ykgj,heap_loop_price;nia.
Qed.
 
Definition YF9 C p b:=covered_starts(fun _ _ s0 k=>Yb3 C QG.entry_call(set_clock k s0)p b).
Theorem Ykgl C b:YF9 C YdB b ->phase_ok Transactions(Ykgj C b).
Proof.
intros Price;refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
exact(Ykgk(set_clock k s0)C b M B U P Row).
Qed.
 
Definition Yea {F} C root(start:state 64 F) (rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yh f=Some(ps,(body,rt)) ->rate f=Some n ->Yb3 C root start body n.
Definition Ycn(l:list(mlstring*N))f:option N:=match List.find(fun a=>bool_decide(fst a=f))l with Some a=>Some(snd a)|None=>None end.
Definition paid_quote(c:mlstring ->option N)l p:=rate_quote(YmC c 2)c(Ycn l)400%nat p.
Fixpoint paid_table(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yh f with Some(_,(p,_))=>match paid_quote c l p with Some n=>paid_table c((f,n)::l)fs|None=>None end|None=>None end end.
Lemma YHG {F} C root(start:state 64 F)l f n:Yea C root start(Ycn l) ->
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb3 C root start body n) ->Yea C root start(Ycn((f,n)::l)).
Proof.
intros E P g ps body rt m D Q;unfold Ycn in Q;cbn[List.find fst]in Q;destruct(bool_decide(f=g))eqn:Eq;[|exact(E g ps body rt m D Q)].
apply bool_decide_spec in Eq;subst g;injection Q as<-;exact(P ps body rt D).
Qed.
Local Opaque rate_quote YmC Ycn.
Lemma paid_quote_ok {F} C root(start:state 64 F)c l p n:YiD root start c ->Yea C root start(Ycn l) ->paid_quote c l p=Some n ->Yb3 C root start p n.
Proof. intros E R Q;unfold paid_quote in Q;exact(YkgV C(YmC c 2)c(Ycn l)root start(fun q m W=>YW4 _ _ _ 2 E q m W)E R 400%nat p n Q). Qed.
Theorem Ykgm {F} C root(start:state 64 F)c names:YiD root start c ->forall l m,Yea C root start(Ycn l) ->paid_table c l names=Some m ->Yea C root start(Ycn m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[paid_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(paid_quote c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ m _ Q);refine(YHG C root start l f n R _).
intros ps0 body rt D0;rewrite D in D0;injection D0 as _<- _;exact(paid_quote_ok C root start c l p n E R W).
Qed.
End QkE.
Module QdKN.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QG Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QK1 QnX QwW Qlq Qwl QwK Qva QEQ QpX QAG Qq4 Qek Qel Qke QdK0 QJN QxQ QdK1 QdKH QCt QcB QbM QDi QdJP QdIq QdJu QdKI QdJ1 QdJR QdKG QdKK Qoe QjZ QcL QGI QrK Qwp QeO QkE.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate guestAst panSem.evaluate evaluate_decls.
 
Definition Ykgn:list(mlstring*N):=((strlit "u256_mod",mod_price)::(strlit "u256_mulmod",Ykch)::(strlit "u256_addmod",Ykch)::(strlit "fn_mul",Ykck)::(strlit "u256_divmod",YkQn)::(strlit "u256_div",YkQo)::
(strlit "decode_transaction",Ybql)::(strlit "decode_access_list",records_price)::(strlit "decode_blob_hashes",hashes_price)::(strlit "decode_authorizations",grants_price)::
(strlit "tx_put_access_list",YkYF)::(strlit "tx_put_blob_hashes",YkYA)::(strlit "tx_put_authorizations",YkYD)::Ykdi)%list.
Definition least(a b:option N):option N:=match a,b with Some x,Some y=>Some(N.min x y)|Some x,None=>Some x|None,y=>y end.
Definition Ykgo(a b c:list(mlstring*N))f:option N:=least(Ycn a f) (least(sharp_listed b f) (QdK3.listed c f)).
Definition Ykgp(m:Yos)f(o:option N):Yos:=match o with Some n=>m|+ (f,n)|None=>m end.
Definition Ykgq names a b c:Yos:=List.fold_left(fun m f=>Ykgp m f(Ykgo a b c f))names Ykau.
Definition Ykgr(sm m:Yos)f:option N:=match FLOOKUP Yh f with None=>None|Some(ps,(p,_))=>least(YaW sm f) (least(YmC(YaW m)2 p) (least(traversal_quote f ps(YaW m)p) (cell_body m p)))end.
Definition Ykgs sm(m:Yos)f:Yos:=Ykgp m f(Ykgr sm m f).
Definition Ykgt names(sm:Yos):Yos:=List.fold_left(Ykgs sm)names Ykau.
Definition Ykgu:list mlstring:=List.map strlit["trap_with";"alloc";"memzero";"htab_new";"state_fresh_tx";"rlp_be_len";"rlp_header_len";"rlp_list_header_len";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";"rlp_put_be";"rlp_encode_word";"heap_mark";"u256_limb";"u256_to_be_min";"rlp_write_header";"memcpy";"rlp_encode_bytes";"heap_release";"tx_put_u256";"tx_put_to";"rlp_encode_list_header";"tx_put_access_list";"tx_put_blob_hashes";"tx_put_authorizations";"tx_encode_generic";"encode_transaction";"u256_fits_word";"u256_sub";"u256_shr";"tx_chain_id";"u256_is_zero";"u256_lt";"u256_gt";"keccak_f1600";"keccak_absorb_block";"keccak256";"tx_signing_hash_mode";"signing_hash_pre155";"u256_add";"u256_eq";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"u256_add_carry";"secp_accel_modmul_p";"fp_sqr";"fp_mul";"fp_add";"secp_accel_fp_pow4";"fp_sqrt";"fp_neg";"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"secp_accel_modmul_n";"fn_mul";"secp_accel_fn_pow4";"fn_inv";"ec_set_infinity";"ec_double";"u256_bit";"fp_inv";"secp_accel_normalize";"secp_accel_init_block";"secp256k1_init";"ec_add_affine";"ec_mul";"fp_sub";"ec_add";"max";"ec_is_infinity";"ec_mul2";"ec_to_affine";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_transaction_public_key";"sender_address_from_public_key";"recover_sender_with_chain_id";"count_tokens_in_data";"memeq";"calculate_intrinsic_cost";"validate_transaction";"min";"calculate_total_blob_gas";"htab_hash";"htab_find_slot";"htab_insert_raw";"htab_grow";"htab_set";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";"scratch_alloc";"_rlp_validate_items_body";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"mul64x64";"u256_mul_full";"fee_mul";"u256_from_word";"u256_mul";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"sk_make";"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"check_transaction";"acct_copy";"jset";"set_account";"acct_is_empty";"htab_slot";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"increment_nonce";"set_account_balance";"te_new";"tx_has_access_list";"tx_is_blob";"tx_is_setcode";"msg_new";"compute_contract_address";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"state_snapshot";"mark_account_created";"frame_mem_mark";"frame_mem_alloc";"compute_jumpdests";"lst_new_scratch";"htab_new_scratch";"htab_count";"frame_new";"frame_open";"rlp_put_u256";"recover_authority";"warm_address";"validate_authorization_checks";"account_exists";"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"set_code";"set_delegation";"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"prepare_dispatch";"depth0_prepare";"frame_mem_release";"state_restore";"refill_frame_state_gas";"frame_halt";"frame_start";"run_frames";"process_message";"ceil32";"words_of";"create_finish";"process_create_message";"process_message_call";"udiv";"udiv_small5";"create_ether";"lst_new";"logs_encoded_bound";"add_to_bloom";"logs_bloom";"rlp_finish_list";"encode_logs";"encode_receipt";"lst_push";"clear_account_preserving_balance";"st_le32";"st_le64";"get_pre_tx_account";"idx_start_account";"bal_ensure_account";"lst_upsert_idx";"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"add_code_change";"stor_lookup";"compact_to_nibbles";"node_new_leaf";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"_decode_witness_node_body";"_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage";"add_storage_write";"remove_storage_write";"update_builder_from_tx";"htab_union_into";"merge_tx_into_block";"incorporate_tx_into_block";"process_transaction";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"].
Definition Ykgv:Yos:=Ykgt Ykgu(Ykgq Ykgu Ykgn QDi.sharp_rows YkgE).
Definition Ykgw(m:Yos)names:list N:=List.map(fun f=>match YaW m f with Some n=>n|None=>0 end)names.
Definition Ykgx:list N:=Eval vm_compute in Ykgw Ykgv Ykgu.
Definition Ykgy:list(mlstring*N):=List.filter(fun a=>negb(snd a=?0)) (List.combine Ykgu Ykgx).
Definition Ykgz(m:Yos)l:bool:=List.forallb(Ykdj(YaW m))l.
Lemma Ykh0:Ykgz Ykgv Ykgy=true.
Proof. vm_compute;reflexivity. Qed.
Section Fine.
Context {F:Type}.
Local Opaque Ykau Yh Ykdi QDi.sharp_rows YkgE YmC traversal_quote cell_body Ykgy Ykgv Ykgu.
Lemma Ykh1(a b:mlstring ->option N):@Ydt F a ->@Ydt F b ->@Ydt F(fun f=>least(a f) (b f)).
Proof.
intros A B f ps p sh n D Q;destruct(a f)as[x|]eqn:X,(b f)as[y|]eqn:Y;cbn[least]in Q;try discriminate Q;injection Q as<-.
- destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A f ps p sh x D X)|exact(B f ps p sh y D Y)].
- exact(A f ps p sh x D X).
- exact(B f ps p sh y D Y).
Qed.
Lemma Ykh2 p(a b:option N)n:(forall x,a=Some x ->@Yci F YI p x) ->(forall x,b=Some x ->@Yci F YI p x) ->least a b=Some n ->@Yci F YI p n.
Proof.
intros A B Q;destruct a as[x|],b as[y|];cbn[least]in Q;try discriminate Q;injection Q as<-;auto.
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];auto.
Qed.
Lemma Ykh3 l:List.Forall(@YN2 F)l ->@Ydt F(Ycn l).
Proof.
intros G f ps p sh n D Q;unfold Ycn in Q;destruct(List.find _ l)as[[g m]|]eqn:E;[|discriminate Q];injection Q as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
Qed.
Lemma known f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit f))=Some p ->@Yci F YI p n ->@YN2 F(strlit f,n).
Proof. intros D B ps q sh E;cbn[fst snd]in*;rewrite E in D;injection D as<-;exact B. Qed.
Lemma Ykh4:List.Forall(@YN2 F)Ykgn.
Proof.
unfold Ykgn.
repeat apply List.Forall_cons;[..|exact(Ykdn F)];(eapply known;[vm_compute;reflexivity|]).
- exact(Ykcg F). - exact(Ykci F). - exact(Ykcj F). - exact(Ykcl F). - exact(word_work F). - exact(YkQp F).
- exact(Ykg0 F _ _ _ _ _ transaction_decl YkSl). - exact(records_work F). - exact(hashes_work F). - exact(grants_work F).
- exact(YkYG F). - exact(YkYB F). - exact(YkYE F).
Qed.
Lemma empty_env:@Ydt F(YaW Ykau).
Proof. exact Ykaw. Qed.
Lemma Ykh5 m f o:@Ydt F(YaW m) ->(forall ps p sh n,FLOOKUP Yh f=Some(ps,(p,sh)) ->o=Some n ->@Yci F YI p n) ->
@Ydt F(YaW(Ykgp m f o)).
Proof. intros E P;destruct o as[n|];[|exact E];refine(YIV m f n E _);intros ps p sh D;exact(P ps p sh n D eq_refl). Qed.
Lemma Ykh6:@Ydt F(Ykgo Ykgn QDi.sharp_rows YkgE).
Proof. exact(Ykh1 _ _(Ykh3 _ Ykh4) (Ykh1 _ _(YkVK F)YkgN)). Qed.
Lemma Ykh7 names:@Ydt F(YaW(Ykgq names Ykgn QDi.sharp_rows YkgE)).
Proof.
unfold Ykgq;refine(YoE _(fun m=>@Ydt F(YaW m))_ names Ykau empty_env).
intros m f E;refine(Ykh5 m f _ E _);intros ps p sh n D Q;exact(Ykh6 f ps p sh n D Q).
Qed.
Lemma Ykh8 sm m f:@Ydt F(YaW sm) ->@Ydt F(YaW m) ->@Ydt F(YaW(Ykgs sm m f)).
Proof.
intros S E;refine(Ykh5 m f _ E _);intros ps p sh n D Q;unfold Ykgr in Q;rewrite D in Q.
refine(Ykh2 p _ _ n(fun x X=>S f ps p sh x D X)_ Q);intros x X.
refine(Ykh2 p _ _ x(fun y Y=>YaIa _ 2 E p y Y)_ X);intros y Y.
exact(Ykh2 p _ _ y(fun z Z=>YaKI f ps p sh _ z E D Z) (fun z Z=>YkXq F m p z E Z)Y).
Qed.
Lemma Ykh9 sm names:@Ydt F(YaW sm) ->@Ydt F(YaW(Ykgt names sm)).
Proof. intro S;unfold Ykgt;exact(YoE(Ykgs sm) (fun m=>@Ydt F(YaW m)) (fun m f E=>Ykh8 sm m f S E)names Ykau empty_env). Qed.
Local Transparent Ykgv.
Lemma full_env:@Ydt F(YaW Ykgv).
Proof. unfold Ykgv;exact(Ykh9 _ Ykgu(Ykh7 Ykgu)). Qed.
Local Opaque Ykgv.
Theorem YkhA:List.Forall(@YN2 F)Ykgy.
Proof.
pose proof full_env as E;pose proof Ykh0 as K;unfold Ykgz in K;rewrite List.forallb_forall in K.
apply List.Forall_forall;intros[f n]In ps p sh D;specialize(K _ In);unfold Ykdj in K;cbn[fst snd]in K,D|- *.
destruct(YaW Ykgv f)as[k|]eqn:Q;[|discriminate K];apply N.eqb_eq in K;subst k;exact(E f ps p sh n D Q).
Qed.
End Fine.
 
Definition Yjh(l:list(mlstring*N))f:option N:=match Ycn l f with Some n=>Some n|None=>Ycn Ykgy f end.
Definition YkhB(l:list(mlstring*N))f:=match Ycn l f with Some _=>l|None=>match FLOOKUP Yh f with None=>l|Some(_,(p,_))=>if uses(Ycn l)p then match YmC(Yjh l)2 p with Some n=>(f,n)::l|None=>l end else l end end.
Definition YkhC l:=List.fold_left YkhB Ykgu l.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yh Ykgy YmC uses Ykgu.
Lemma YIb l:List.Forall(YbU root start)l ->YiD root start(Yjh l).
Proof.
intros G f ps p sh n D Q;unfold Yjh in Q;destruct(Ycn l f)as[m|]eqn:R.
- injection Q as<-;unfold Ycn in R;destruct(List.find _ l)as[[g k]|]eqn:E;[|discriminate R];injection R as<-.
apply List.find_some in E as[In Eq];cbn[fst]in Eq;apply bool_decide_spec in Eq;subst g.
exact(proj1(List.Forall_forall _ _)G _ In ps p sh D).
- exact(Ye1 root start p n(Ykh3 _ YkhA f ps p sh n D Q)).
Qed.
Lemma YkhD l f:List.Forall(YbU root start)l ->List.Forall(YbU root start) (YkhB l f).
Proof.
intro G;unfold YkhB;destruct(Ycn l f);[exact G|];destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(uses _ p);[|exact G];destruct(YmC _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in*;rewrite D in D0;injection D0 as<- <- <-.
exact(YW4 root start _ 2(YIb l G)p n Q).
Qed.
Theorem YkhE l:List.Forall(YbU root start)l ->List.Forall(YbU root start) (YkhC l).
Proof. intro G;unfold YkhC;exact(YoE YkhB(List.Forall(YbU root start))YkhD Ykgu l G). Qed.
End Over.
End QdKN.
Module QdKO.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import Qzi QdJ0 Qyn QdJ1 QdJR Qam QDi QdKN QkE.
 
Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl")))
(DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)]
(Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]])))
(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=3825909825783.
Definition log_loop_price:N:=16*10^21.
Definition push_specs:specs:=[(strlit "lst_push",Ygf push_price)].
Lemma YkhF:List.In(strlit "lst_push",push_price)Ykgy.
Proof. assert(H:List.existsb(fun a=>bool_decide(a=(strlit "lst_push",push_price)))Ykgy=true)by(vm_compute;reflexivity).
apply List.existsb_exists in H as(a&In&E);apply bool_decide_spec in E;subst a;exact In. Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
destruct(FLOOKUP Yh(strlit "lst_push"))as[[ps[body sh]]|]eqn:D.
- refine(YxX _ _ ps body sh push_price D _);exact(proj1(List.Forall_forall _ _)YkhA _ YkhF ps body sh D).
- intros ps body sh D';congruence.
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiL,Yje in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yci F YI log_loop log_loop_price.
Proof.
refine(YsU F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(16*10^21)with 16000000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Yfm(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+3825909827000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkXz _ 8 m eq_refl Ch)as Top;unfold Yje in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkXy _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Yfm(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QdKO.
Module IRBackCapBuilderShift.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 Qa3f QyN QfK Qa4v QrO QxI QFh QbW QvD QwD QhT Qek Qel.
Open Scope N_scope.
Import Qa1 QaE QW8 QfZ Qaa Qke.
Import list.
Import words.
Import option.
Import extra.
Import Lia.
Open Scope N_scope.
 
Section Raise.
Context {F:Type}.
Variable d:N.
Local Abbreviation S:=(state 64 F).
Definition raised(s:S):S:=set_clock(clock s+d)s.
Definition calm(p:prog 64)(s:S):Prop:=forall t,evaluate(p,s)=(Some TimeOut,t) ->False.
Lemma YkhG p s q u:calm p s ->child_run p s q u ->calm q u.
Proof.
intros C E t R;pose proof(Yis1 _ _ _ _ _ E R)as X.
destruct(evaluate(p,s))as[r v]eqn:Z;cbn[fst]in X;subst r;exact(C v Z).
Qed.
Lemma YkhH root s q u:calm root s ->reached root s q u ->calm q u.
Proof. intros C R;induction R;[exact C|eapply YkhG;eauto]. Qed.
Lemma YN4 p s r t:evaluate(p,s)=(r,t) ->r<>Some TimeOut ->evaluate(p,raised s)=(r,raised t).
Proof. intros R N;exact(evaluate_add_clock_eq p s r t d(conj R N)). Qed.
Lemma YkhI s e:eval(raised s)e=eval s e.
Proof. apply eval_upd_clock_eq. Qed.
Lemma YkhJ s es:OPT_MMAP(eval(raised s))es=OPT_MMAP(eval s)es.
Proof. apply opt_mmap_eval_upd_clock_eq1. Qed.
Lemma YkhK s:clock s<>0 ->dec_clock(raised s)=raised(dec_clock s).
Proof.
intro Z;unfold raised,dec_clock;destruct s;cbn in*;unfold set_clock;cbn;f_equal;lia.
Qed.
Lemma YkhL ls s:clock s<>0 ->set_locals ls(dec_clock(raised s))=raised(set_locals ls(dec_clock s)).
Proof. intro Z;rewrite(YkhK s Z);reflexivity. Qed.
Lemma YkhM s f args b ls rt:QJ.entry_call s f args b ls rt ->QJ.entry_call(raised s)f args b ls rt.
Proof.
intros(vs&A&L&Z);exists vs;rewrite YkhJ;split;[exact A|split;[exact L|]].
change(clock s+d<>0);lia.
Qed.
Lemma YkhN p s q u:child_run p s q u ->child_run p(raised s)q(raised u).
Proof.
intro E;destruct E.
- refine(dec_run x sh e p(raised s)val _ H0);now rewrite YkhI.
- constructor.
- constructor;exact(YN4 _ _ _ _ H ltac:(discriminate)).
- constructor;now rewrite YkhI.
- pose proof H as(vs&_&_&Z);rewrite<-(YkhL ls s Z);econstructor;exact(YkhM _ _ _ _ _ _ H).
- pose proof H as(vs&_&_&Z);rewrite<-(YkhL ls s Z);econstructor;exact(YkhM _ _ _ _ _ _ H).
- rewrite<-(YkhK s H1);econstructor;[rewrite YkhI;exact H|exact H0|change(clock s+d<>0);lia].
- eapply while_next_run;[rewrite YkhI;exact H|exact H0|change(clock s+d<>0);lia| |exact H3].
rewrite(YkhK s H1);apply YN4;[exact H2|destruct H3;subst;discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key exn(set_locals(locals s)u)))with(set_var key exn(set_locals(locals(raised s))(raised u))).
eapply handler_run;[exact(YkhM _ _ _ _ _ _ H)| |exact H1|exact H2|exact H3].
rewrite(YkhL ls s Z);apply YN4;[exact H0|discriminate].
- pose proof H as(vs&_&_&Z).
change(raised(set_var key val(set_locals(locals s)u)))with(set_var key val(set_locals(locals(raised s))(raised u))).
eapply continuation_run;[exact(YkhM _ _ _ _ _ _ H)| |exact H1|exact H2].
rewrite(YkhL ls s Z);apply YN4;[exact H0|discriminate].
Qed.
Theorem YGx root s q u:reached root s q u ->reached root(raised s)q(raised u).
Proof. intro R;induction R;[constructor|eapply reached_child;[eassumption|now apply YkhN]]. Qed.
End Raise.
Section Work.
Context {F:Type}.
Variables(charge:prog 64->N)(d:N).
Local Abbreviation up:=(@raised F d).
Lemma YkhO(low high:@subrun F)cap:
(forall p t,clock t<cap ->calm p t ->high p(up t)=low p t) ->forall p s,clock s<=cap ->calm p s ->work_layer charge high p(up s)=work_layer charge low p s.
Proof.
intros Sub p;induction p;intros st Lim C;cbn[work_layer];try reflexivity;f_equal.
- rewrite YkhI;destruct(eval st e)as[v|]eqn:E;[|reflexivity].
destruct(bool_decide _)eqn:B;[|reflexivity];apply bool_decide_spec in B.
exact(IHp(set_var _ v st)Lim(YkhG _ _ _ _ C(dec_run _ _ _ _ _ _ E B))).
- destruct(evaluate(p1,st))as[r t]eqn:E.
assert(N:r<>Some TimeOut)by(intros ->;exact(YkhG _ _ _ _ C(seq_left_run _ _ _)_ E)).
rewrite(YN4 d _ _ _ _ E N).
pose proof(IHp1 st Lim(YkhG _ _ _ _ C(seq_left_run _ _ _)))as L.
destruct r;[exact L|rewrite L;f_equal].
apply IHp2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact(YkhG _ _ _ _ C(seq_right_run _ _ _ _ E))].
- rewrite YkhI;destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
pose proof(YkhG _ _ _ _ C(branch_run _ _ _ _ _ E))as X.
destruct(negb _);[exact(IHp1 _ Lim X)|exact(IHp2 _ Lim X)].
- unfold Yam;rewrite YkhI.
destruct(eval st e)as[[[w]|fs|name fs]|]eqn:E;try reflexivity.
destruct(bool_decide(w=n2w 0))eqn:W;cbn[negb andb];[reflexivity|].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite E,W;cbn[negb];rewrite Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;cbn[negb];apply N.eqb_neq in Z.
assert(W0:w<>n2w 0)by(intro X;rewrite(proj2(bool_decide_spec _)X)in W;discriminate W).
rewrite(YkhK d st Z).
pose proof(YkhG _ _ _ _ C(while_body_run _ _ _ _ E W0 Z))as Cb.
destruct(evaluate(p,dec_clock st))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YN4 d _ _ _ _ R N);cbv beta iota zeta.
rewrite(IHp(dec_clock st)ltac:(change(clock st-1<=cap);lia)Cb);f_equal.
destruct(Yk8 r)eqn:K;[|reflexivity].
assert(Next:r=None \/r=Some Continue)by(destruct r as[[]|];try discriminate K;auto).
apply Sub;[pose proof(evaluate_clock _ _ _ _ R)as L;change(clock u<=clock st-1)in L;lia|].
exact(YkhG _ _ _ _ C(while_next_run _ _ _ _ _ _ E W0 Z R Next)).
- unfold YhX;rewrite YkhJ.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkhL d ls st Z).
pose proof(YkhG _ _ _ _ C(called_run _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YN4 d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct o as[[dst[[tag[key h]]|]]|];try reflexivity.
destruct(bool_decide(_=tag))eqn:T;[|reflexivity];apply bool_decide_spec in T;subst.
change(eshapes(up st))with(eshapes st);destruct(FLOOKUP(eshapes st)_)as[sh1|]eqn:Q;[|reflexivity].
change(is_valid_value(up st))with(is_valid_value st).
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1.
refine(Sub _ _ _(YkhG _ _ _ _ C(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En R Q V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
- unfold YhX;rewrite YkhJ.
destruct(OPT_MMAP(eval st)_)as[vs|]eqn:A;[|reflexivity].
change(panSem.code(up st))with(panSem.code st);destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|reflexivity].
destruct(clock st=?0)eqn:Z.
{ exfalso;apply N.eqb_eq in Z.
refine(C(empty_locals st)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Z;reflexivity. }
assert(Zu:(clock(up st)=?0)=false)by(apply N.eqb_neq in Z;apply N.eqb_neq;change(clock st+d<>0);lia).
rewrite Zu;apply N.eqb_neq in Z;cbv zeta.
assert(En:QJ.entry_call st _ _ b ls sh)by(exists vs;exact(conj A(conj L Z))).
rewrite(YkhL d ls st Z).
pose proof(YkhG _ _ _ _ C(bound_run _ _ _ _ _ _ _ _ _ En))as Cb.
destruct(evaluate(b,set_locals ls(dec_clock st)))as[r u]eqn:R.
assert(N:r<>Some TimeOut)by(intros ->;exact(Cb _ R)).
rewrite(YN4 d _ _ _ _ R N);cbv beta iota zeta.
assert(Lb:clock(set_locals ls(dec_clock st))<cap)by(change(clock st-1<cap);lia).
rewrite(Sub _ _ Lb Cb);f_equal.
destruct r as[[]|];try reflexivity.
destruct(_&&_)%bool eqn:V;[|reflexivity];apply andb_true_iff in V as[V1 V2];apply bool_decide_spec in V1;apply bool_decide_spec in V2.
refine(Sub _ _ _(YkhG _ _ _ _ C(continuation_run _ _ _ _ _ _ _ _ _ _ _ En R V1 V2))).
pose proof(evaluate_clock _ _ _ _ R)as X;change(clock u<=clock st-1)in X;change(clock u<cap);lia.
Qed.
Lemma YkhP m:forall m' p s,(m<=m')%nat ->(N.to_nat(clock s)<=m)%nat ->calm p s ->YbM charge m' p(up s)=YbM charge m p s.
Proof.
induction m as[|m IH];intros m' p s Le Lim C.
- destruct m';cbn[YbM];apply(YkhO _ _ 0);try exact C;try lia;intros;lia.
- destruct m' as[|m'];[lia|];cbn[YbM];apply(YkhO _ _(N.of_nat(Datatypes.S m)));[|lia|exact C].
intros q t Lt Ct;apply IH;[lia|lia|exact Ct].
Qed.
Theorem YkhQ p s:calm p s ->source_work charge p(up s)=source_work charge p s.
Proof.
intro C;unfold source_work;apply YkhP;[|lia|exact C].
change(clock(up s))with(clock s+d);lia.
Qed.
End Work.
 
Definition Yjg(d:N)(s0:state 64 HostMemory)(k:N):Prop:=exists res t,evaluate(QG.entry_call,set_clock k s0)=(res,t) /\res<>Some TimeOut/\d<=clock t.
Theorem YkhR d(P Q:_ ->_ ->_ ->_ ->Prop):covered_starts(fun input ctxt s0 k=>Yjg d s0 k ->P input ctxt s0 k) ->
(forall input ctxt s0 k,calm QG.entry_call(set_clock k s0) ->P input ctxt s0(k+d) ->Q input ctxt s0 k) ->covered_starts Q.
Proof.
intros A Back input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
pose proof(Yis3 _ _ Good)as N.
pose proof(YN4 d _ _ _ _ Run N)as Run2.
apply Back.
- intros v V;rewrite V in Run;injection Run as<- _;exact(N eq_refl).
- refine(A input Gas out events Beh Cover Req Payload Raw Len ctxt s0(k+d)res(raised d t)Decls D Run2 Good _).
exists res,(raised d t);split;[exact Run2|split;[exact N|]];change(d<=clock t+d);lia.
Qed.
Theorem YkhS d p n:covered_starts(fun _ _ s0 k=>Yjg d s0 k ->Yb2 QG.entry_call(set_clock k s0)p n) ->Yjx p n.
Proof.
intro A;refine(YkhR d _ _ A _).
intros input ctxt s0 k C B s r t w At M Run N W.
pose proof(YkhH _ _ _ _ C At)as Cs.
refine(B(raised d s)r(raised d t)w(YGx d _ _ _ _ At)M(YN4 d _ _ _ _ Run N)N _).
rewrite(YkhQ _ d p s Cs);exact W.
Qed.
Theorem YkhT d s0 k p s r t:Yjg d s0 k ->reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->d<=clock t.
Proof.
intros(res&v&Run&_&Late)At R.
assert(X:clock(snd(evaluate(QG.entry_call,set_clock k s0)))<=clock(snd(evaluate(p,s)))).
{ clear R;induction At as[|q w a u Q IH E];[reflexivity|exact(N.le_trans _ _ _ IH(YEn _ _ _ _ E))]. }
rewrite Run,R in X;cbn[snd]in X;lia.
Qed.
End IRBackCapBuilderShift.
Module QdKP.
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
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qam Qbt Qao QSt Qfl QfE Qco QbL Qgo Qbw Qbj.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qdx QaG Qac QaL Qax QAt QYb QNI QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm Q1s QUI Qwa QaN Qkg Qc4 Qcps Qcpt Qcpu.
Import QED Qcq8 Qcq4 QaU QPw QagN QcqI QcqO QcqJ Qbu Qao QcqR QcqE Qds QacN QdN Qbg QacO QcqH QcqD QcqF QcqG QcqC Qa0 QPt QaV QcmS QcqU QcqQ.
 
Section Walk.
Variables(K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=Yh.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->L s ->forall q t,reached p s q t ->mark q=true ->Site q t.
Local Abbreviation Yj7S:=(Qcpg.Yj7S K leaf effect root start L same leaves effects).
Local Abbreviation Yj7Q:=(Qcpg.Yj7Q K L same).
Local Abbreviation Yj7O:=(Qcpg.Yj7O effect root start L effects).
Theorem YkhU p:walk K mark allow leaf cut effect(fun _ _=>false)p=true ->forall s q t,reached root start p s ->L s ->reached p s q t ->mark q=true ->Site q t.
Proof.
induction p;intros Check st site fin Root Init At Mark;cbn[walk]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Root)Safe At);congruence];match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_sites _ st Stop Root Init site fin At Mark);apply andb_true_iff in Check as(Off&Check);apply Bool.negb_true_iff in Off;try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(YP _ _ coded _ _ Root)as Cs;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;destruct Check as(Free&Body).
exact(IHp Body _ _ _ Path(Yj7Q m val st Free Init)Tail Mark).
- destruct Check as((A&B) &Prefix);inversion Edge;subst.
+exact(IHp1 A _ _ _ Path Init Tail Mark).
+apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path(Yj7S p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- destruct Check as(A&B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;
[exact(IHp1 A _ _ _ Path Init Tail Mark)|exact(IHp2 B _ _ _ Path Init Tail Mark)].
- destruct Check as((Body&Ord) &Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Root Init At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+exact(IHp Body _ _ _ Path Here Tail Mark).
+match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_|- _=>pose proof(YfT p Ord _ _ _ B)as Flow;pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;destruct R as[->| ->];[|contradiction Flow];refine(IH(clock u)ltac:(lia)u eq_refl Path(Yj7S p Keep _ u _ Here B)Tail);eapply reached_child;[exact Root|eapply while_body_run;eassumption]end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
rewrite orb_false_r in Check.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ Cs E Check)as Bad;pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence end.
- destruct Check as(((Allowed&Free) &Rest) &Effect);rewrite orb_false_r in Allowed;inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ Cs E Allowed)as Bad;pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence end.
+apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(YaU mark allow closed _ _ _ _(YP _ _ coded _ _ Path)Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>refine(IHp Rest _ _ _ Path(Yj7Q m w _ Free(Yj7O _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);split;reflexivity end.
Qed.
End Walk.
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
Local Abbreviation Before:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKP O item bs arr tx msg(Yy3 bo rcs j).
Hypothesis Facts:Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Local Abbreviation credit_live:=(QcqR.credit_live O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation credit_address:=(QcqR.credit_address O bs bo log caller rcs j).
Local Abbreviation YjBL:=(QcqR.YjBL O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjBN:=(QcqR.YjBN O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation YjBM:=(QcqR.YjBM O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts Writers).
Theorem credit_sites:Pk caller ->forall q u,reached Yb4 caller q u ->YjBJ q=true ->credit_live u/\Yj91 q=true.
Proof.
intros P q u At0 Mark0.
destruct create_walk as(Closed&Walk).
refine(YkhU YXv YjBJ late(fun _=>false)Yj91 YjBK
Yb4 caller credit_live(fun q u=>credit_live u/\Yj91 q=true)
(proj1(path_mapped _ _ _ _ M0 Root))Closed YjBL _ YjBM _ Yb4 Walk caller q u(reached_root _ _)
(conj(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(Yj9I caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p s Cut At Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[Yj91]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya2 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer YjBJ late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yh)Quiet Next);congruence. }
destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.
Lemma credit_memory:Pk caller ->forall p args,YN p(strlit "create_ether")args ->forall a,credit_address a ->forall u b ls rt r t,reached Yb4 caller p u ->QJ.entry_call u(strlit "create_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->memory t a=memory u a.
Proof.
intros P p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:YjBJ p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites P p u At Mark)as(Inv&Cut).
assert(Effect:YjBK(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with Yj91(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true&&sender_args args=true)in Cut;cbn in Cut.
change(sender_args args&&true=true);rewrite Cut;reflexivity. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(YjBM p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(YjBN _ a After Addr)(eq_sym(YjBN _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed&Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(Yer _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(YdVp _ _ Closed(b,set_locals ls(dec_clock u))Cu Good err t E).
Qed.
Theorem credit_frames out logs:Pk caller ->
(forall a,YjAu caller out logs a ->credit_address a) ->YjBF caller out logs/\
forall p args,YN p(strlit "create_ether")args ->YcF Yb4 caller(field_word bo rcs)p(strlit "create_ether")args.
Proof.
intros P Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold YjAy in*;rewrite(credit_memory P p args Here a(Cells a In)u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_&_&_&_& (_&Steady) &_).
unfold field_word in*;rewrite(credit_memory P p args Here _(or_introl Steady)u b ls rt r t At Enter E Finish);exact Same.
Qed.
 
Theorem YkhV out logs hp:Pk caller ->Ya caller(strlit "out")out ->Yj caller out 16=panSem.Word logs ->Yo caller hp ->w2n out+96<=w2n hp<=w2n Yz ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out ->
(forall a,YjAu caller out logs a ->credit_address a) ->YjAr caller out logs hp.
Proof.
intros P Out Slot H Fit Front Above Room Cells.
destruct(credit_frames out logs P Cells)as(Logs&_).
destruct Facts as(Bo&_).
assert(Apart:forall a,YjAu caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W:Yy3 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yq in Hi by(pose proof(w2n_lt hp);lia);lia. }
refine(YjBG caller bo out logs hp(path_mapped _ _ _ _ M0 Root)Out Slot _ Bo Apart Logs).
exists hp;split;[exact H|lia].
Qed.
End Before.
 
Theorem YkhW {F}(s:state 64 F)out logs base:mapped s ->logs<>n2w 0 ->YD4 s logs(Ysl YG base) ->YjAr s out logs base ->forall en,reached Yb4 s(Yi guestFn_encode_receipt)en ->YjAq en.
Proof.
intros M Nz Data Carry en At.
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
intros h Hh _.
assert(h=hp)by(unfold Yo in Hh,He;rewrite He in Hh;now injection Hh);subst h.
exists logs;exact(conj Le Rows).
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Section Closed.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
 
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma prefix_query s key ret t:reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
exact(Yj6w O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(Ends _ _ _ _(YdWx start caller s(evaluate_decls_functions _ guestAst s0 D)Root At)Ev)World Ps A K).
Qed.
Lemma prefix_held:YjBz O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in*.
assert(In0:reached Yb4 caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:Yzx start caller b en)by(split;[exact In0|exact(Yn _ _ _ _ _ _ Root(Y6Z _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(Yj7s bs tx log msg fence first u ls key K)as Ke.
pose proof(Yj9b input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,Yzx start caller(Yi guestFn_get_account)s ->Pk s ->Ya s(strlit "addr")key0 ->Key s key0 ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
exact(Yj9a O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0(Yj9b input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(Ends _ _ _ _(proj2 Ats)Es)). }
refine(Yj9L u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(Yj9Y O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(Yj9Z O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem YkhX:del<>n2w 0 ->forall en,reached Yb4 caller(Yi guestFn_encode_receipt)en ->YjAq en.
Proof.
intros Nz;destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
refine(YkhW caller out logs hp(path_mapped _ _ _ _ M0 Root)Nonzero Data _).
exact(YkhV O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr prefix_query
be0 rcs skey fee j(YjC0 O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0 prefix_held
out logs hp P Out Slot H Fit Front Above Room Cells).
Qed.
End Closed.
End Exit.
End QdKP.
Module QdKQ.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT Qdg QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qav Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz QaM Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP QaC Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QbN QgO QbE QgM QfZ Qck Qfk QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QED QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qao Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 QAm Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QNe QN Qaq QG Qae QxJ QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q82 Q7k Qd3U Qd3V.
Import QgF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qnv QuC Qd5p QRD QQn Qcrh Qod QTf QHh Qzw QLK QRI QST QIz Qur QpT QFE Qc0 Qdz QRx QrH Qic Qcb Qchn Qcu8 QPE Qv1 QCN Qu3 QGm QSE QZO QLH Qcrk Qd6o Qd6r Qd6v Qd6w.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x.
 
Definition YkhY(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->exists bs pl rows n bo arr tx log buf msg fence first,payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96).
Theorem YkhZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaD start(lower+1+1+1+1+1) ->YkhY start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YMI input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YKW input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaF _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLB start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaE _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YQD input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDv start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrh.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YDr input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGv input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGw input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(YjZs input ctxt s0 k(lower+1)(lower+1+1+1)b en sc e bo arr pl rows n bs c raw stb rcs
D U P Sponge CodeBo BsBo CBs Mb Seed Rcs RawEnd ArrStb At Guard Entry Linked Hit Indexed ltac:(lia)Fee FeeLinks)as(tx1&msg1&rd1&rn1&rc1&sd1&sn1&cap1&j1&Ts1&_&_&_&Bound&_&Away&_& ((_&Vr1&_) & (_&Vs1&_) &_)).
destruct(YjZr start en sc pub count M At Hit Pub Count)as(j&Index&Lt).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_& (_&_&_& (Vr&_) & (Vs&_) &_) & (MsgP& (_&LogBo&BoArr&ArrTx&_) &_&SKO&_)).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in Sk;change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
rewrite Sk in Sk1;injection Sk1 as<-;rewrite Jl in J1;injection J1 as<-.
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
rewrite Ts in Ts1;injection Ts1 as<-.
set(V:=YiH raw rd rc stb sd scap)in*.
assert(Heap:exists hp:word 64,w2n rd+8*rc<=w2n hp/\w2n sd+8*scap<=w2n hp).
{ destruct Facts as(_&_&_&_&_& (_&_&_& (_&_&_&_&F1&_) & (_&_&_&_&F2&_) &_) &_);exists packet;exact(conj F1 F2). }
assert(Same:rd1=rd/\rc1=rc/\sd1=sd/\cap1=scap).
{ destruct Vr as(A1&_&A3);destruct Vr1 as(B1&_&B3);destruct Vs as(E1&_&E3);destruct Vs1 as(F1&_&F3).
rewrite A1 in B1;rewrite A3 in B3;rewrite E1 in F1;rewrite E3 in F3.
injection B1 as ->;injection F1 as ->;apply(f_equal(fun v=>match v with Word x=>w2n x end))in B3;apply(f_equal(fun v=>match v with Word x=>w2n x end))in F3;cbn beta iota in B3,F3.
destruct Heap as(hp&H1&H2);pose proof(w2n_lt hp);pose proof(w2n_lt tx).
pose proof(proj1(proj2(proj2(Bound rd1(8*rc1)ltac:(right;right;right;left;auto)))));pose proof(proj1(proj2(proj2(Bound sd1(8*cap1)ltac:(do 5 right;auto))))).
rewrite !w2n_n2w,!N.mod_small in B3 by lia;rewrite !w2n_n2w,!N.mod_small in F3 by lia;auto. }
destruct Same as(-> & -> & -> & ->).
assert(VB:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n tx/\w2n bs+80<=w2n b0)by(intros b0 len I;apply Bound;right;right;exact I).
destruct(Position env Be)as(EnvBo&_&EnvLog);specialize(EnvLog log Jl).
assert(EnvTx:w2n(env+n2w 32)%w+24<=w2n tx)by lia.
 
destruct Admit2 as(e2&pl2&rows2&n2&bo2&arr2&tx2&log2&buf2&Route2&Ts2&J2&Ac)eqn:AdmitE;clear AdmitE.
rewrite Ts in Ts2;injection Ts2 as<-;rewrite Jl in J2;injection J2 as<-.
destruct(YiLv start sc e2 _ bs pl rows n bo arr tx log buf msg fence first _ pl2 rows2 n2 bo2 arr2 buf2 M Route2 Sponge Tabs(proj1(proj1(proj2(proj2 Facts))))Warm Ac)as(world&item&Gaps&_&Live&JGap&_).
pose proof Cache as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(One:forall w q,YaC sc w q ->w=world0/\Yx q=Yx item0/\forall p i,YZ q p i ->YZ item0 p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(h2=hp)by(unfold Yo in Hpc,Hh2;rewrite Hpc in Hh2;now injection Hh2);subst h2.
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item0)by(rewrite A1 in A2;now injection A2).
split;[reflexivity|split;[exact Addr|]].
rewrite(Ya8 sc hp hp q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
assert(Low:forall w q,YaC sc w q ->forall p i,YZ q p i ->w2n p+i<=w2n bs \/w2n arr+128<=w2n p)by(intros w q L p i Sg;destruct(Split p i(proj2(proj2(One w q L))p i Sg))as[B|(B&_)];auto).
assert(VClear:forall w q,YaC sc w q ->forall b0 len,V b0 len ->forall p i,YZ q p i ->YV b0 len p i).
{ intros w q L b0 len I p i Sg;destruct(Low w q L p i Sg)as[B|B].
- pose proof(VB b0 len I);unfold YV;lia.
- destruct L as(h&Hh&_&_&_&Wq);refine(Away h w q Hh Wq b0 len p i _ Sg B);right;right;exact I. }
assert(AtItem:forall w q,YaC sc w q ->forall p i,YZ q p i ->YZ item p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Live as(h&Hh&_&_&_&N1& (_&A1) &_&_&R1).
assert(h2=h)by(unfold Yo in Hh,Hh2;rewrite Hh in Hh2;now injection Hh2);subst h2.
assert(w=world)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item)by(rewrite A1 in A2;now injection A2).
rewrite(Ya8 sc h h q item(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
set(A:=fun(b0:word 64)(len:N)=>V b0 len \/(b0=log/\len=YJ) \/(b0=tx/\len=72)).
assert(Jb:16<=YJ)by(vm_compute;discriminate).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate).
destruct(Clears bo arr pl rows n bs c en sc els ret packet tx msg A Places State At Hit Enter Body ltac:(lia)Ts Msg)as(fence2&first2&Exit&After).
{ intros b0 len[I|[(-> & ->)|(-> & ->)]];[pose proof(VB b0 len I);lia|lia|lia]. }
{ intros w q L b0 len[I|[(-> & ->)|(-> & ->)]]p i Sg;[exact(VClear w q L b0 len I p i Sg)|exact(JGap p i(AtItem w q L p i Sg))|exact(proj1(proj2(Gaps p i(AtItem w q L p i Sg))))]. }
assert(RcsArr:w2n rcs+16*j+24<=w2n arr)by lia.
assert(RcsRaw:w2n rcs+16*j+24<=w2n raw)by lia.
assert(VTx:forall b0 len,V b0 len ->w2n b0+len<=w2n tx)by(intros b0 len I;exact(proj1(proj2(proj2(VB b0 len I))))).
destruct(YjaA input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j world item fence2 first2
D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Cont Facts Places Admit2 FeeLinks
Bo Be Index Cf FeeKey EnvBo EnvLog EnvTx PlHi RowLo RowHi KeyLo KeyLog1 ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx Live)as(fence1&first1&Packet& (Top&Own) &_).
- intros b0 len[(-> & ->)|[I|(-> & ->)]]p i Sg.
+destruct(Low _ _ Live p i Sg);unfold YV,Yc6;lia.
+exact(VClear _ _ Live b0 len I p i Sg).
+destruct(Low _ _ Live p i Sg);unfold YV;lia.
- exact Exit.
- exact After.
- exact(Results en sc els ret packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j
Places State At Hit Enter Body ltac:(lia)Facts Index ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx(fun w q L b0 len I=>proj2(After w q L)b0 len(or_introl I))).
- exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence1,first1;exact(conj Packet(conj Top Own)).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd6x.
Local Opaque evaluate Yh guestAst.
Theorem Ykha input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->forall lower,lower<=clock start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkhY start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaD start(lower+1+1+1+1+1))by exact(Yjmd input ctxt s0 k(lower+1)D(YjZf start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjK4 input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(YkhZ input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdKQ.
Module QX6.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation listing:=(listed(Ykfq++Ykfo)).
Definition YyL:=Yi guestFn_htab_union_into.
Definition Ykhb:=match YyL with Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition YLM:=Yi guestFn_destroy_storage.
Definition Ykhc:=match YLM with Dec _ _ _ p=>p|_=>Skip end.
Definition destroy_rest:=match Ykhc with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition YXI:=match destroy_rest with Seq _ p=>p|_=>Skip end.
Definition Ykhd:=match YXI with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>Skip end.
Definition Ykhe:=match Ykhd with Seq(While _ b)_=>b|_=>Skip end.
Definition Ykhf:=match Ykhd with Seq _ p=>p|_=>Skip end.
Definition union_step:N:=51638118288619.
Definition Ykhg:N:=59289937939914.
Definition YMw:N:=6337635180400.
Lemma union_step_checked:YdL listing Ykhb=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhh:YdL listing Ykhe=Some Ykhg.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhi:YdL listing Ykhf=Some YMw.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition Ykhj n:=8000000000000+(4+Ykhg)*n.
Lemma Ykhk(c:word 64)n:w2n c<=n ->n<2^63 ->YGr c<=n.
Proof.
intros Le Small;unfold YGr,Yfa.
change(w2n(n2w 0:word 64))with 0;change(INT_MIN 64)with(2^63);change(dimword 64)with(2*2^63).
rewrite !N.mod_small by lia;lia.
Qed.
Lemma Ykhl {F}(s:state 64 F)k sh e p a:
(forall v,eval s e=Some v ->QcT.YbM(set_var k v s)p a) ->QcT.YbM s(Dec k sh e p)((1+operand_steps e)+a).
Proof.
intros Body r t j E Good W;eapply Yq4;[|exact E|exact Good|exact W].
intros v V u o h;exact(Body v V o u h).
Qed.
Lemma Ykhm {F} key sh f args tail a b(s:state 64 F):mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->QcT.YbM(set_locals ls(dec_clock s))body a) ->
(forall body ls rt v u,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->shape_of v=sh ->QcT.YbM(set_var key v(set_locals(locals s)u))tail b) ->QcT.YbM s(DecCall key sh f args tail)(YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)]=>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry res u j R ok J)as body_bound end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _)eqn:G;[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry]=>destruct(YaL YI tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;assert(Shape:shape_of v=sh)by(apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence);pose proof(cont body ls ret v u Entry R Shape o final z T good H)end.
injection W as<-;lia.
Qed.
Local Opaque YdL.
Theorem counted_union_work {F}(s:state 64 F)src count n:mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QcT.YbM s YyL(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykhb).
assert(Exact:QcT.YbM s YyL(union_counted(YGr count))).
{ set(work:=YI loop+(YI loop+union_step)*YGr count).
replace(union_counted(YGr count))with(declaration_work YyL(1+(work+2)))by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YGr count+2)))=14+(4+union_step)*YGr count);lia).
apply(YWn YyL s(1+(work+2)));intros cap A.
pose proof(Ytb _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YHh loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye8 F _ YLT(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykhb count union_step eq_refl eq_refl eq_refl(@Ye8 F _ YLT _ _ union_step_checked)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykhk count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
 
Definition Ykhn {F}(s:state 64 F)n(inner:word 64):=exists c,Yj s inner 24=panSem.Word c/\w2n c<=n.
Definition Ykho {F}(s:state 64 F)n:=exists tx outer addr,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yj s tx 32=panSem.Word outer/\Ya s(strlit "addr")addr/\
Yrw s outer(Ykhn s n).
Theorem Ykhp {F}(s:state 64 F)inner count n:mapped s ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->Yj s inner 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QcT.YbM s YXI(30+((4+Ykhg)*n+YMw)).
Proof.
intros M Name Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykhe).
set(work:=YI loop+(YI loop+Ykhg)*YGr count).
pose proof(Ykhk count n Le Small)as V.
assert(Exact:QcT.YbM s YXI(declaration_work YXI(1+(work+YMw)))).
{ apply(YWn YXI s(1+(work+YMw)));intros v In.
cbn[eval]in In;rewrite Name in In;injection In as<-.
intros cap A.
assert(T:Ya(set_var(strlit "inner")(ValWord inner)s)(strlit "inner")inner)by(unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ytb _ _ _ _ _ _ T Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)(set_var(strlit "inner")(ValWord inner)s))).
apply(YHh loop Ykhf work YMw entry M);[|exact(@Ye8 F _ YLT _ _ Ykhi)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykhe count Ykhg eq_refl eq_refl eq_refl(@Ye8 F _ YLT _ _ Ykhh)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
first[change(declaration_work YXI(1+(work+YMw)))with(2+(5+(2+(1+(4+(4+Ykhg)*YGr count+YMw)))))in B|change(declaration_work YXI(1+(work+YMw)))with(3+(5+(2+(1+(4+(4+Ykhg)*YGr count+YMw)))))in B|change(declaration_work YXI(1+(work+YMw)))with(4+(5+(2+(1+(4+(4+Ykhg)*YGr count+YMw)))))in B|change(declaration_work YXI(1+(work+YMw)))with(5+(5+(2+(1+(4+(4+Ykhg)*YGr count+YMw)))))in B|change(declaration_work YXI(1+(work+YMw)))with(6+(5+(2+(1+(4+(4+Ykhg)*YGr count+YMw)))))in B].
pose proof(N.mul_le_mono_l _ _(4+Ykhg)V);lia.
Qed.
Definition destroy_guard:=match destroy_rest with Seq p _=>p|_=>Skip end.
Lemma Ykhq {F}(s u:state 64 F)inner:FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord inner]) ->evaluate(destroy_guard,s)=(None,u) ->u=s.
Proof.
intros Name Run;change destroy_guard with(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite Name in Run.
change((if negb(bool_decide((if word_cmp asm.Equal(n2w 1:word 64)(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(panLang.Return(Const(n2w 0)),s)else evaluate(Skip,s))=(None,u))in Run.
replace(word_cmp asm.Equal(n2w 1:word 64)(n2w 0))with false in Run by(vm_compute;reflexivity).
rewrite(proj2(bool_decide_spec(n2w 0=n2w 0:>word 64))eq_refl)in Run;cbn[negb]in Run.
rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run;congruence.
Qed.
Lemma Ykhr {F}(s u:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)<>(None,u).
Proof.
intros Name Run;change destroy_guard with(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite Name in Run;rewrite(evaluate_eqn(panLang.Return _))in Run;change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(None,u))in Run;discriminate Run.
Qed.
Definition get_price:N:=1255862677210.
Lemma Ykhs:listing(strlit "htab_get")=Some get_price.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykht:YdL listing destroy_guard=Some 7.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykhu {F}(s u:state 64 F)n inner:Yl u=Yl s ->Ykhn s n inner ->Ykhn u n inner.
Proof.
intros E(c&G&Le);exists c;split;[|exact Le];unfold Yj.
replace(memory u)with(memory s)by(symmetry;exact(f_equal(@memory _ _)E));exact G.
Qed.
Theorem Ykhv {F}(s:state 64 F)n:mapped s ->Ykho s n ->n<2^63 ->QcT.YbM s YLM(Ykhj n).
Proof.
intros M(tx&outer&addr&Ts&Slot&Addr&Values)Small.
set(scan:=30+((4+Ykhg)*n+YMw)).
assert(Exact:QcT.YbM s YLM(5+(YI Ykhc+(get_price+(1+(7+scan)))))).
{ apply(Ykhl s(strlit "outer")One(Ya9(strlit "ts")32)Ykhc);intros v V.
assert(v=ValWord outer)as ->.
{ cbn[Ya9 Yfs eval extra.OPT_MMAP]in V;rewrite Ts in V;change(mem_load One(tx+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in V.
rewrite(proj1 WORD_ADD_0)in V;cbn[mem_load mem_load_f]in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Slot;rewrite Slot in V;injection V as<-;reflexivity. }
set(en:=set_var(strlit "outer")(ValWord outer)s).
assert(O:Ya en(strlit "outer")outer)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya en(strlit "addr")addr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Entry:forall body ls rt,QJ.entry_call en(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]body ls rt ->body=Yi guestFn_htab_get/\FLOOKUP ls(strlit "t")=Some(ValWord outer) /\FLOOKUP ls(strlit "key")=Some(ValWord addr)).
{ intros body ls rt(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite O,A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code en)with(code s)in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as<- <- <-;split;[reflexivity|split;reflexivity]. }
change Ykhc with(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]destroy_rest).
apply(Ykhm _ _ _ _ _ get_price(1+(7+scan))en M).
- intros body ls rt E;destruct(Entry body ls rt E)as(-> &_).
intros r t k Run Ok W;refine(YLT _ _ _ _ _ _ Ykhs(set_locals ls(dec_clock en))r t k M Run Ok W);vm_compute;reflexivity.
- intros body ls rt v u E Run Shape;destruct(Entry body ls rt E)as(-> &Lt&Lk).
set(st:=set_locals ls(dec_clock en))in*.
pose proof(Yx2 st u v(proj1 M)Run)as Fr;change(Yl st)with(Yl s)in Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
set(af:=set_var(strlit "m")v(set_locals(locals en)u)).
assert(Name:FLOOKUP(locals af)(strlit "m")=Some v)by(unfold af;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change destroy_rest with(Seq destroy_guard YXI).
apply(YsL af destroy_guard YXI 7 scan).
+intros r t k Ru Ok W;exact(@Ye8 F _ YLT _ _ Ykht af r t k Mu Ru Ok W).
+intros w Go;destruct(YK0 st u v Run)as[Miss|(x&val&_&_&Hit)].
*exfalso;rewrite Miss in Name;exact(Ykhr af w Name Go).
*destruct(YHR v Shape)as(flag&value&Pair);pose proof Hit as Both;rewrite Pair in Both;injection Both as _ Value;subst val.
assert(Found:evaluate(Yi guestFn_htab_get,st)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),u))by(rewrite<-Hit;exact Run).
destruct(Ykhu s af n value Fr(YMX st u outer addr value _(proj1 M)Lt Lk Values Found))as(c&G&Le).
rewrite Hit in Name;pose proof(Ykhq af w value Name Go)as ->.
exact(Ykhp af value c n Mu Name G Le Small). }
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B;unfold scan,Ykhj in*.
change(YI Ykhc)with 3 in B||(let x:=eval vm_compute in(YI Ykhc)in change(YI Ykhc)with x in B).
unfold get_price,YMw in B;lia.
Qed.
End QX6.
Module QdKR.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import QdJ6 QX6 Qlk QagB.
Definition Y8W:prog 64:=match bloom_log_row with|Dec _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end.
Definition Ykhw:=While(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y8W.
Lemma topic_round_budget F:@Yci F YI Y8W 1000000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y8W in change Y8W with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Theorem Ykhx {F}(s:state 64 F)nt:mapped s ->Ya s(strlit "nt")nt ->Ya s(strlit "j")(n2w 0) ->w2n nt<=1048576 ->QcT.YbM s Ykhw 1100000000000.
Proof.
intros M Nt J Le r t k E Good W.
pose proof(Yaaj s(strlit "j")(strlit "nt")Y8W nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YGr nt)in B.
pose proof(Ykhk nt 1048576 Le ltac:(vm_compute;reflexivity));lia.
Qed.
End QdKR.
Module QdKS.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import QdJ6 QX6 Qlk QagB QdKR QDv.
Definition Ykhy:=match bloom_log_row with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Definition Ykhz:=match bloom_log_row with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Yki0:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "log");Const(n2w 16)]).
Definition next_row:prog 64:=Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]).
Definition Yki1:=Dec(strlit "nt")One Yki0(Dec(strlit "j")One(Const(n2w 0))(Seq Ykhw next_row)).
Example whole_row:bloom_log_row=Dec(strlit "log")One Ykhy(Seq Ykhz Yki1).
Proof. reflexivity. Qed.
Lemma Yki2 F:@Yci F YI Ykhz 1000000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Ykhz in change Ykhz with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
Lemma next_row_price F:@Yci F YI next_row 4.
Proof.
refine(YsU F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];unfold next_row;open_step;gwalk;unfold after;lia.
Qed.
Definition Yki3 {F}(s:state 64 F):=forall v u n,eval s Ykhy=Some v ->evaluate(Ykhz,set_var(strlit "log")v s)=(None,u) ->eval u Yki0=Some n ->exists nt,n=ValWord nt/\w2n nt<=1048576.
Theorem Yki4 {F}(s:state 64 F):mapped s ->Yki3 s ->QcT.YbM s bloom_log_row 1200000000000.
Proof.
intros M Count;rewrite whole_row.
set(k:=declaration_work Yki1(1+(1100000000000+4))).
assert(B:QcT.YbM s(Dec(strlit "log")One Ykhy(Seq Ykhz Yki1))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YWn;intros v V.
apply Yzq;[intros r t j;apply(Yki2 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YWn;intros n N z[= <-].
destruct(Count v u n V Run N)as(nt& -> &Small).
apply Yzq.
- apply(Ykhx _ nt);[exact Mu| | |exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdKS.
Module QdKT.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Import Qcl Qax QQX QcqB.
Local Abbreviation enc:=(Yi guestFn_encode_receipt).
Local Abbreviation bl:=(Yi guestFn_logs_bloom).
Definition Yki5(p:prog 64):bool:=match p with|Seq(panLang.Call _ f[Var Local k;Const n])(Dec j _ _ _)=>bool_decide(f=strlit "memzero" /\ k=strlit "out" /\ n=n2w 256/\ j=strlit "n")
|_=>false end.
Definition Yki6(f:funname):=bool_decide(f=strlit "logs_bloom").
Definition Yki7(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Yki6 f|_=>false end.
Definition Yki8 f:=receipt_callee f&&negb(bool_decide(f=strlit "encode_receipt")).
Example bloom_checks:forallb(YqQ Yki5 Yki6)(functions guestAst)=true/\
forallb(YaG(YhY Yki5(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY Yki5(fun _=>false))(fun _=>true)enc=true/\
forallb(YaG Yki7 Yki8)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yki8)(functions guestAst)=true/\
excludes_site(fun _=>false)Yki8 enc=true/\
List.filter Yki7(Qci.subs enc)=[YdWg].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yki9 {F}(s t:state 64 F):code s=Yh ->reached enc s bl t ->exists u ls rt,lreach enc s YdWg u/\
QJ.entry_call u(strlit "logs_bloom")[loc "logs";loc "bloom"]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct bloom_checks as(D&P&Top&T&Fm&H&Only).
destruct(Yf2 Yki5(fun _=>false)Yki6 D P enc s t bl C Top eq_refl At eq_refl)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Yki6 in N;apply bool_decide_spec in N;subst f.
assert(Mk:Yki7 p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YM3 Yki7 Yki8 enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter Yki7(Qci.subs enc)))by(apply List.filter_In;split;[exact(Qci.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdKT.
Module QdKU.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Lemma YkiA {F}(s en:state 64 F)key e tail n hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->lreach(DecCall key One(strlit "alloc")[e]tail)s YdWg en ->exists b,mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
lreach tail b YdWg en/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w n))).
Proof.
intros M H Fit Small V E.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ E)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Body)];[discriminate Bad|].
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with lreach _ ?x _ _=>exists x end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body Gl))).
Qed.
Ltac no_bloom R:=exfalso;pose proof(Qci.lreach_sub _ _ _ _ R)as X;vm_compute in X;repeat destruct X as[X|X];discriminate X||contradiction.
Lemma YkiB {F}(s en:state 64 F)g y no:lreach(Seq YdWg(YdWe g y no))s YdWg en ->s=en.
Proof.
intros R;destruct(Qeq.lreach_seq _ _ _ _ _ R)as[(Bad&_)|[Left|(m&_&Right)]];[discriminate Bad| |no_bloom Right].
destruct(Qeq.lreach_first _ _ _ _ Left)as[(_&E)|(p&u&E&_)];[symmetry;exact E|inversion E].
Qed.
End QdKU.
Module QdKV.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Definition YRT {F}(s:state 64 F)hp out st pad front:=mapped s/\Ya s(strlit "out")out/\Yo s hp/\ Yb5 s st pad front/\
w2n hp<=w2n Yz/\w2n out<=heapEnd/\w2n out+256<=w2n hp.
Theorem YkiC {F}(s:state 64 F)hp out st pad front data i n:YRT s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->i<n ->Yj9o s data n ->Ysl front out(YvE s data i+n2w 16)%w ->Yki3 s.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(Yj9t s data i v P I Read)as ->.
set(row:=YvE s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QagB.bloom_inv s hp out st pad front a u).
{ refine(QagB.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(Qag6.YdUQ 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:Qcq7.bloom_inv s hp out st pad front a u).
{ refine(Qcq7.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (Qag6.YdUQ 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qby.Yaa(memory s)row 16);split;[|exact(proj1(Rows i Active))].
rewrite(Yj9u u row 16 z L Field);unfold Qby.Yaa;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
End QdKV.
Module QdKW.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec.
Lemma YkiD {F}(s t:state 64 F)hp out st pad front:YRT s hp out st pad front ->evaluate(QagB.bloom_log_row,s)=(None,t) ->YRT t hp out st pad front/\ forall a,Ysl front out a ->memory t a=memory s a.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)Run.
assert(High:forall a,w2n front<=w2n a ->w2n Yz<=w2n a ->Qcq7.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:Qcq7.bloom_safe s hp out st pad front a QagB.bloom_log_row).
{ unfold QagB.bloom_log_row;cbn[first_loop Yi guestFn_logs_bloom body].
repeat first[apply Qcq7.bloom_dec;[discriminate|]|apply Qcq7.bloom_seq|apply Qcq7.bloom_while;[reflexivity|]|apply Qcq7.bloom_assign;discriminate|apply Qcq7.bloom_add;[exact Hi|exact Cap|exact A|exact B|lia|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
assert(Low:forall a,w2n front<=w2n a ->w2n a+8<=w2n out ->QagB.bloom_inv s hp out st pad front a t).
{ intros a A B.
assert(Safe:QagB.bloom_safe s hp out st pad front a QagB.bloom_log_row).
{ unfold QagB.bloom_log_row;cbn[first_loop Yi guestFn_logs_bloom body].
repeat first[apply QagB.bloom_dec;[discriminate|]|apply QagB.bloom_seq|apply QagB.bloom_while;[reflexivity|]|apply QagB.bloom_assign;discriminate|apply QagB.bloom_add;[exact Hi|exact Cap|exact A|lia|exact B|vm_compute;reflexivity]]. }
exact(Safe s t(conj M(conj O(conj H(conj S eq_refl))))Run). }
split.
- destruct(High(n2w(2^64-1))ltac:(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt front);change(dimword 64)with(2^64)in*;lia)ltac:(vm_compute;discriminate))as(Mt&Ot&Ht&St&_).
exact(conj Mt(conj Ot(conj Ht(conj St(conj Hi(conj Cap Fit)))))).
- intros a(A& [B|B]);[exact(proj2(proj2(proj2(proj2(Low a A B)))))|exact(proj2(proj2(proj2(proj2(High a A B))))) ].
Qed.
End QdKW.
Module QdKX.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YRT s hp out st pad front/\ YD4 s logs(Ysl front out) /\
Ynl s logs=n/\ Ya s(strlit "p")(YoI s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma rows_work {F}(s:state 64 F)hp out st pad front logs n:row_inv s hp out st pad front logs n n ->QcT.YbM s rows(YI rows+(YI rows+1200000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(Ynt YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>row_inv s hp out st pad front logs n fuel)1200000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(Yeko x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(Yki4(dec_clock x) (proj1 Setup)
(YkiC(dec_clock x)hp out st pad front(YoI x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L))))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfT row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YkiD(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(proj1(Y1L x u logs _ Layout Keep))as LayoutU.
assert(Cn:Ynl u logs=Ynl x logs)by(unfold Ynl,Qby.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoI u logs=YoI x logs)by(unfold YoI,Qby.Yaa;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybi(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybi(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhO(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End QdKX.
Module QdKY.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdKX QDv QcT QlK Qw9 QI6 QdIr QdJ6 Qgt.
Definition clear_bloom:=YFt(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yi guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yci F YI clear_bloom 1000000.
Proof.
refine(YsU F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YFt,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YWH;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yci F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(YsU F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YRT s hp out st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front out) ->QcT.YbM s(Yi guestFn_logs_bloom)5200000000000000000000.
Proof.
intros Setup Logs Data;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=5200000000000000000000-2000000).
assert(Q:QcT.YbM s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzq;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YD4 u logs(Ysl front out)).
{ refine(proj1(Y1L s u _ _ Data _));intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
apply YWn;intros n Nv p Pv i[= <-].
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 8)Lu)(Qby.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe d _ _(n2w 0)Ld)(Qby.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoI u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoI u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ynl u logs)(Ynl u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynl;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzq rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdKY.
Module QdKZ.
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
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Import QdKU QdKY QdKV QcT.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->QcT.YbM(set_locals ls(dec_clock en))p 5200000000000000000000.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->lreach(YdWh g yes no)s YdWg en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data R.
destruct(YkiA s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkiB _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb5 en st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- QcT.YbM ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _).
destruct(Y1L s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &_).
assert(Shift:forall a,Ysl front buf a ->Ysl front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3z in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QdKZ.
Module QdKa.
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
Import Qcq9 QdKU QdKZ SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qeq.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjAM s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUP "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qeq.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qeq.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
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
exact(bloom_ready y t hp buf st pad front g yes no logs(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY Scope).
Qed.
End QdKa.
Module QdKb.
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
Import QdKU QdKZ QdKa SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YD4 s logs(Ysl front hp) ->lreach(Yi guestFn_encode_receipt)s YdWg t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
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
destruct(YkiA b t(strlit "buf")YdWo _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybe _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybe _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdWp "succeeded")(YdWp "tx_type")YdWq YdWr)head YdWg t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Ysl front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y1L s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdKb.
Module QdKc.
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
Import QcqG QdKT QdKb QdKZ.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->YjJ(Yky(w2n out+96))s ->YdWB s out ->reached Yb4 s(Yi guestFn_encode_receipt)en ->YjAq en ->forall t,reached(Yi guestFn_encode_receipt)en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)5200000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdXD s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdXC s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yki9 en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdKc.
Module QdKd.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import Qzi Qyn.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiL(w2n(p-(d+n2w 9))%w)|_=>800 end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps(fun _ _=>True)).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(YkRp F)|exact(YkRy F)|exact(YkRv F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiL ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>YsN(w2n n)|_=>0 end)YPe);(strlit "rlp_finish_list",priced finish_steps(fun _ _=>True))].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YkS0 F)|exact(finish_list_spec F)]. Qed.
Definition enc_price:N:=100000000000000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000000000000*i.
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=YcR+100/\b<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh YgP str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yi panLang.body
ZIP map List.map fst snd List.app rev List.rev YkP4 YdzM priced returns Ygf pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiL n<=1000000000000.
Proof. unfold YiL,Yje;lia. Qed.
Lemma short_string n:YsN n<=1000000000000.
Proof. unfold YsN,Yje;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiL ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=unfold after,enc_price,YcR in*;repeat match goal with|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H|H:?c<=YsN ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H
end;repeat match goal with|H:?c<=1100000000000|- _=>revert H|H:?c<=1000000000000|- _=>revert H
end;clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Yci F YI(Yi guestFn_encode_logs)enc_price.
Proof.
refine(YsU F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(YgZ w(lg+n2w 0)%w) (YgZ w(lg+n2w 8)%w);intros p n.
apply(Yfm(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y7G _ _ In)as Top;unfold Yje in Top.
assert(Rest:a<=50000000000000000000000)by lia.
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsN,Yje in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YkPP T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,YsN,Yje in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YPe]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(Yfm(topics_state p n lg d i q(YgZ u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(YgZ w' (YgZ u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,YcR in*;lia.
- unfold after,YsN in*;lia. }
intros l v b(j&t&old& -> &Small&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,YcR in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,YcR,YsN,Yje in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YPe]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,YcR,enc_price,YsN in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,YcR in*;lia).
unfold after,YsN in*;lia.
- unfold tail;enc_reduce.
abstract(repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];try exact I;try solve[apply Hx;tail_pay Cost Small Rest Pay];exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]];tail_pay Cost Small Rest Pay).
Qed.
End QdKd.
Module QdKe.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition after_message(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YkiE(p:prog 64):=match p with DecCall k _ f _ q=>bool_decide(k=strlit "out")&&bool_decide(f=strlit "process_message_call")&&after_message q|_=>false end.
Example after_message_sites:forallb(YqQ after_message(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhY after_message YkiE)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY after_message YkiE)(fun _=>true)QG.entry_call=true/\
after_message QG.entry_call=false/\after_message Yeu=true/\after_message YbfH=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yeu YbfH Ybf Yhl.
Lemma message_decl:FLOOKUP Yh(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)).
Proof. exact output_wrapper_decl. Qed.
Theorem YkiF(start caller:S):mapped start ->reached QG.entry_call start Yeu caller ->exists site ls ret out,reached QG.entry_call start YcP site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) /\
caller=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret).
Proof.
intros M At;destruct after_message_sites as(A&B&E&N&Y&Sysn).
destruct(Yf2 _ _ _ A B _ _ _ _(proj1 M)E N At Y)as(p&u&Rp&Edge& [Par|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Par.
cbn[YkiE]in Par;apply andb_true_iff in Par as(Par&Q);apply andb_true_iff in Par as(K&Fn).
apply bool_decide_spec in K;apply bool_decide_spec in Fn;subst.
match type of Rp with reached _ _ ?b _=>assert(Hit:invokes_name(strlit "process_message_call")b=true)by(cbn[invokes_name];apply bool_decide_spec;reflexivity);pose proof(Yc4(invokes_name(strlit "process_message_call"))QG.entry_call start u b(proj1 M)Rp Hit)as Found;change(List.In b(YUj(strlit "process_message_call")))in Found end.
destruct route_callers as(_&_&_&_&_&Only&_);rewrite Only in Found.
destruct Found as[Sys|[Ord|[]]].
{ pose proof(eq_trans(eq_sym(f_equal YdKs Sys))YdKt)as T;cbn[YdKs]in T;subst;congruence. }
rewrite<-Ord in Rp;rewrite<-Ord in Edge;clear Ord Hit.
unfold YcP in Edge;inversion Edge;subst.
- exfalso;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
pose proof(Yb2W _ _ A u _ _ _ _ _(YP _ _(proj1 M)_ _ Rp)Enter Y)as Z;discriminate Z.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>rename H into Enter end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename H into Run end.
pose proof(YP _ _(proj1 M)_ _ Rp)as Cu.
destruct(Y3b u _ _ _ _ _ _ _ _ Cu Enter message_decl)as(Eb&_);subst.
assert(In0:reached QG.entry_call start Ybf _)by(eapply reached_child;[exact Rp|eapply bound_run;exact Enter]).
destruct(YAW _ _ _(YP _ _(proj1 M)_ _ In0)Run)as(out& -> &_).
match type of Run with evaluate(_,set_locals ?ls _)=(_,?z)=>exists u,ls,z,out end.
split;[exact Rp|split;[|split;[exact Run|reflexivity]]].
match goal with H:shape_of _=_|- _=>idtac end.
exact Enter.
Qed.
 
Definition YkiG(caller:S)(good:word 64->Prop):Prop:=exists out,Ya caller(strlit "out")out/\YjJ(Yky(w2n out+96))caller/\YdWB caller out/\
(good out ->forall en,reached Yb4 caller(Yi guestFn_encode_receipt)en ->YjAq en).
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
End Facts.
End QdKe.
Module QdKf.
Import Qchu Qid Qao QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK Qcr Qms QCY QoF Qb5t QcN QiL Qpq QN Qae Qbo Qcu Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI QciD QdY Qb8n QwM QhU Qhr QIq QciF QcH QkN QaA Qgf Qar QT Qdz QbF QSK QHa Qxq QQ Qab QdT Qao QJ QfO QcZD QcYt QcYu Qqb Qb8k QcN QiL QN Qam QadP Qcu.
Import alignment.
Import QciG Qchs QciH QcZF QciE QcUz Qxr Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde Qclg Qcli Qcl1 Qcl0 Qckw QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 Qar QaA QbF Qdz Qaz QY Qb0 QbV QCY Qcu.
Import SourceSemantics.
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad QciM QMv QciN Qse QMI Qag Qij QciO Qckm QuN Qckv QJq Qod QlS Qac Qar QhD Q2F Qckw QN Qckz Qcl0 Qckq Qckx Qcky Qdz Qcks Qcku Qgf QcH Qao QcR QcG5 QaU QcjG QcJf.
Import extra.
Import Qgf QXo.
Import asm.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Import lemmas.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh.
Import QavS QadN QadO QadM QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG Qaf Qah Qac Qaa.
Import QuN QavU QcGl Qar QT QSK QHa Qxq QaU QQ Qab QdT Qao QJ QcZF QcZC QcN QN Qaq Qae Qam QadP Qcu Qb8j Qb4L Qb6 Qb4G QaS Qqz QRh Qchn Qchs Qay QkZ QUq Qg2 Qb8k QciH Qchx QAp QfO QcZD QiL QMG Qczo QaR Qayc QbP QbF QaA QiG QciC Qu6 Qad Qwh Qcl0 Qcl1 Qclj Qczp QciI QWA Qdz QcyR Qm3 Qaj QwJ Qb4H QdX Qd2t Qd0W QccB QcZW Qd7E QAo Qcn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz QJq Qcks QcL1 QfM QcI QhD Q2F Qr8 QTV QCY Qckv QciM QAo QkZ Qny Qax Qbj QcG5 QHI Qckw Qckx Qckq.
Import QbQR QcH QJ Qaf QT QN QcR Qa2 Qg2 Q5z QaF Qak QaG QQ QG Qaa Qab Qbo Qae Qap Qad QavS Qbn QaU QZ QbG QtW Qdj ProtectedGlobal QU.
Import QOv Qbu Q74 QdN Qah Qac Qao QDU QbQT Qcko QbQS QY Qjn.
Import extra.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Import SourceSemantics.
Import Qckm QuN Qckp QcG8 Qai QaF QcR Qaj.
Import QHa QcZG Qckp Qckz Qckx Qcko QbQR Qckq Qd2R QcZ6 Qcl QcP Qabu Qczv Qczu Qd0P Qd0Q Qd0n Qd0o Qd0p Qd0q.
Import Qd0s QVO QZ1.
Import Qd0t QI5 QbJn QaEz QbC QaT QaF3 QbPk QczS Qcm8 QczR QcG Qdx Qco Qmd Qcn QcyR QczT QczU QczV QwC Qj7 QhH QlS Qb9 QcF QaH Qa3 Qiv Qcj Qa9 QaW Qbd QbL Qax QfE Qfl QaS Qc4 QaI Qczk Qczl Qcl1 Qclj Qckk Qb5t Qb5x Qcl0 Qczn Qchs Qfo QcSP Qxq Qd2O Qd2P.
Import Qcz0 Qczp QciI QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg Q00 Qyd QY4 QOH QT1 Qyp Qi0 QRC QrE QqG QyM Qcc QAX Qn3 Qbu QvW Qga QP4 QqS QCK Qb4 Qdt QSR QbP QbY Qa2 Qky Qav QiG Qaj QfG Qdj Qe2 Qwu Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QR4 QAp Qwh QJh QIG Qn1 QeJ Qic Qcb Qe9 QM2 QG QdL Qbf Qu0 QMG Qd2a Qby Qbs Qcm QcI QnM Qmm Qls Qa7 Qlg Qxt QoO QmJ QUv QWl QdG QUq Q9B QZg QMY QaL Qiz Qak QaG QbG QaD QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq QkT QgI QRP Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6 Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG QcPp QcVG Q5j QmA Qey QMn QM5 Qct Qa8 QeH Qan Qn4 QoH QYw QdW Qas QYl Qczg Qcyz QcTE Qczb QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QTL QYY Q6S QT9 Qnp Qj6 QlA Qbz QaM QRI Qcm7 QczQ Qczh Qczj Qczm Qczr QcyS Q75 Qcu8 QeT Qb2 Qt1 Qbr QiV Qczt QdC Qd0u QuA Qcsp QczW Qaut QbNa QmQ Qd0v Qd1l Qd24 Qd2U Qd2T Qd2N Qd2R Qd2V Qd2P Qd0r Qd1q Qd2M Qd2W Qd2Q Qd2J Qd2X Qd1k Qd2b Qd2I Qm4 QOm QCR Qd2Z Qd2e Qczi Qd2c Qd2f Qd2g Qd2v Qd2u Qd2w Qd2Y Qchu.
Import QaJ FrameIterationWork.
Import Qf5 Qb5x QmY QbD QaK Qcr Qms QoF Qb5t Qpq Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaf Qat QaE Qiu QciC QciD Qb8n QhU QIq QkN QSK QHa Qxq QdT QfO QcZD QcYt QcYu Qqb Qb8k QiL Qam QadP QciG Qchs QciH QcZF QciE QcUz Qxr Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde Qclg Qcli Qcl1 QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 QaA QbF Qaz Qb0 QbV.
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad QciM QMv QciN Qse QMI Qag Qij QciO Qckm QuN Qckv QJq Qod QlS Qac Qar QhD Q2F Qckw QN Qckz Qcl0 Qckq Qckx Qcky Qdz Qcks Qcku QcH Qao QcR QcG5 QaU QcjG QcJf Qgf QXo.
Import asm.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Import lemmas.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh.
Import QavS QadN QadO QadM QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG Qaf Qah Qac Qaa.
Import QuN QavU QcGl Qar QT QSK QHa Qxq QaU QQ Qab QdT Qao QJ QcZF QcZC QcN QN Qaq Qae Qam QadP Qcu Qb8j Qb4L Qb6 Qb4G QaS Qqz QRh Qchn Qchs Qay QkZ QUq Qg2 Qb8k QciH Qchx QAp QfO QcZD QiL QMG Qczo QaR Qayc QbP QbF QaA QiG QciC Qu6 Qad Qwh Qcl0 Qcl1 Qclj Qczp QciI Qd2t QWA Qdz QcyR Qd2x Qd2W QuA QxE Qk6.
Import SourceSemantics.
Import Qad Qml Qay QaY Qau QkR QPL QwB QWI QJP QVE QbW QmO QbC QdP Qa1 QDX Qdf Qmw QaN Qd9 Qbw QDG Quk QIW QJz QaT Qax QOt Qah4 QaS Q7O Qbi QcG Qdx Qc4 Qmd Qcn Qxx QmT QoO Qao QvS Qat QaE Qaw Qco QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qi0 QZ QcR QRC QrE QqG QyM Qcc Qam QAX Qn3 Qbu QvW Qga QP4 QqS QCK.
Import Qb4 Qdt QSR QbP QY QT QbY Qa2 Qky QU Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ Qac Qah QR4 QAp Qwh QJh QcN QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qlp QcQx QcPA Qk6 QxE QcUw Qw8 QcVo QcUq QaH Qcq1 QMI QMG QUv QWl QaU QdG QUq Qaq Qap.
Import Q9B QZg QMY QaL Qiz Qak QaG QbG QaD Qse QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl Qcyz QczW QcTE Qczb QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI Qcm7 QczQ Qczh Qczi Qczj Qczm Qczr QcyS Q75 QiL QcJf QuN QaV Qgf Qcu8 QeT Qb2 Qt1 Qbr QiV Qczt Qod Qdz Qag QdC Qmi Qd9U Qczs Qb6 QcqF Qcpy Qcpw Qby Qn0 QmJ Qauw Qaut Qd6p Qczg Qd8M Qd7E Qd8D Qd8N Qd8O Qd9T Qd9V Qd9W Qf7 Qd8P Qm3 QcI Qcq4 Qcq8 QCb Qd9e QbQW Qd2a Qd9f Qd2u Qd2v Qd2x Qd2f Qd9j Qd9X Qd9Y Qd9c Qd9d Qd9b Qc7 QdJ QwJ.
Import Qd9n Qd9t Qd1k Qd1q Qd9u Qd9v Qr8 Qd9y Qd9w Qb4H QbR2 QbpG Qpq Qd7G Qd7F QdA2 QdA3 QaQ QcM Qd7j QdA4 QdAR QdAh QuC Qd6x.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import QdAi.
Local Example body_message_site:prefix_target(Yn9(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjr).
Proof. vm_compute;reflexivity. Qed.
Definition YkiH(start:S)cut:=forall site els msg packet c frame last,reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->Ya(set_locals els(dec_clock site))(strlit "msg")msg ->Yo site packet ->reached Ybf(set_locals els(dec_clock site))creation_body c ->Ya c(strlit "msg")msg ->evaluate(creation_body,c)=(Some(panSem.Return(ValWord frame)),last) ->cut<=clock last ->Yj last packet 16=Yj c packet 16.
Theorem YkiI input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->YkiH start(lower+1+1+1+1).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits site els msg packet c child last Rsc Enter Me Top AtC Mc Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybf(set_locals els(dec_clock site)))by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(Yn _ _ _ _ _ _ At0 AtC)as Rc.
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
assert(Timed:forall p a r z,reached creation_body c p a ->evaluate(p,a)=(r,z) ->clock last<=clock z).
{ intros p a r z V E;pose proof(YaO _ _ _ _ V)as T;rewrite Run,E in T;exact T. }
destruct(YgK _ _ _ _ body_message_site creation_body c c last _(reached_root _ _)Run)as(w&end_&Path&At&Slots&Eval).
destruct(YjU _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
change(reached creation_body c Ye5 w)in At.
destruct(YRv _ _ _ _ _ creation_body c w end_ _ At Eval)as(vs&q&lw&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ Mpc At)as Ms.
pose proof(Yaj w _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0n _ _ _ _ _ _ _ _ Eval)as Tick.
assert(EnterW:QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ycj lw rt)by(exists vs;repeat split;try assumption;lia).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Mc).
assert(Men:Ya(set_locals lw(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Mw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Timed _ _ _ _ InTail Tail)as TimeT.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals w)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw. }
pose proof(Yn _ _ _ _ _ _ Rc InTail)as Ren.
assert(FrL:Yl last=Yl last_)by(rewrite Close,End;reflexivity).
 
pose proof(Yn _ _ _ _ _ _ Rc At)as Rw.
pose proof(YbN Ye5 w Ye5 w _ _ Ycj lw rt(reached_root _ _)ltac:(split;reflexivity)EnterW)as WP.
change(reached Ye5 w Ycj(set_locals lw(dec_clock w)))in WP.
pose proof(Yn _ _ _ _ _ _ Rw WP)as Rp0.
destruct(YjLL _ mid msg fr(YP _ _(proj1 M)_ _ Rp0)Men Child)as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&TailP&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord fr)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Rp0 OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Rp0 EP)as Rp.
pose proof(YaO _ _ _ _ EP)as Tr.
rewrite Child,TailP in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ TailP)as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 fr msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)as(sc&c1&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&pk&stop&base&wide&_&_&_&Rc1&Path1&Entry&Inc&OpenS&_&_&_&WarmP&ReadsP).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ AtC(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ WP EP))))as Tsite.
change(clock p<=clock site-1)in Tsite.
assert(pk=packet).
{ destruct(YjMZ start site p(lower+1)Yay msg pk els M Base U P Rsc ltac:(lia)Enter Me(proj1 OpenS))as(H&_).
unfold Yo in H,Top;rewrite Top in H;now injection H. }
subst pk.
pose proof(YjOP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&NamesP& (Layout&_&_&Links&_) & ((Own0&_) &_) &_).
assert(c1=c).
{ pose proof Entry as(_&_&_&_&_&_&_&Src&_).
destruct(YjMZ start site c1(lower+1)creation_body msg packet els M Base U P Rsc ltac:(lia)Enter Me Src)as(_&Down).
exact(YjmY _ c1 c(YP _ _(proj1 M)_ _ At0)Down AtC). }
subst c1.
pose proof Orders as(Nib&SpPl&PlBs&Cover&Geo&_&KeyLog&Room&Span&_&_&_&_&_&Lim).
set(e0:=set_locals lw(dec_clock w))in*.
set(a:=(packet+n2w 16)%w).
assert(Off:w2n a=w2n packet+16)by(apply Yq;pose proof(w2n_lt stop);lia).
assert(Cell:YB packet 40 a)by(split;lia).
 
assert(W1:memory e0 a=memory c a).
{ pose proof Entry as(_&_&_&CoverB&_&BsKey&_&Src&_&_&_&Seed&Ln&_&_&_&Reg&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorB).
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ WP EP))as Tw.
refine(YjkG input ctxt s0 k(lower+1)c w e0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)CoverB Geo Src Rc Room Mc Seed Ln Path1 ltac:(lia)eq_refl Reg a _).
split;lia. }
assert(W2:memory p a=memory e0 a).
{ assert(U1:YD QG.entry_call start(lower+1+1))by(intros pp x f args b ls0 sh Pair R Here En Cu Aren;exact(U pp x f args b ls0 sh Pair R Here En ltac:(lia)Aren)).
assert(P1:YC QG.entry_call start(lower+1+1))by(intros tag x sp0 fp0 R Cu;exact(P tag x sp0 fp0 R ltac:(lia))).
change(w2n Yz)with scratchStart in Lim.
destruct(YWT input ctxt s0 k o ls rt1 t fr(lower+1)D U1 P1 Ro Ent Open ltac:(change(clock p)with(clock t)in*;lia)msg Mso ltac:(lia))as(_&HeapT).
change(memory t a=memory e0 a);rewrite HeapT by lia;exact(f_equal(fun m=>m a)(f_equal fst Mo:memory o=memory e0)). }
destruct(Yjma input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP TailP ltac:(lia))as(RowsF&W3).
destruct(YjP0 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin fr(fun _ _=>False)D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS WarmP Links ReadsP
ltac:(intros ? ? [])ltac:(intros ? ? ? ? ? [])TailP ltac:(lia))as(Held&_).
assert(Fmid:Yl en=Yl fin)by(etransitivity;[|exact FrEnd];reflexivity).
assert(NamesC:Ybt c log)by(pose proof Entry as(_&_&_&_&_&_&_&_&_&_&_& (_&Nm&_) &_);exact Nm).
unfold Yj;fold a.
rewrite(creation_packet_exit input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide c w mid last fr _ a
D U P Cover Room Span Geo Nib SpPl ltac:(lia)KeyLog NamesC Rc Mc Run ltac:(lia)InTail(proj1(held_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(fun _=>False)fin fin en Fmid(conj Held(fun q(F:False)=>match F with end))))
(YjmT _ _ _ _ _ _ _ _ _ _ _ fin en Fmid RowsF)Cell).
transitivity(memory en a);[reflexivity|]. now rewrite(f_equal(@memory _ _)Fmid:memory en=memory fin),(W3 a Cell),W2,W1.
Qed.
End QdKf.
Module QdKg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import lemmas.
Import QmT QiV Qdg Qhm Qe8 QuT.
Import finite_map.
Import extra.
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac Qaus QtA Qag.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import QaA QaB QfM QbpA Qar QY QT Qa2 QU Qca Qbc Qe6 Qav QbF Qba Qaj QaM Qbx Qa1 QQ QiV QcH QaK QmJ Qbr Qab Qai Qav6 QFP QbB Qaf QbnR QJ QaV QJ6 Qo9 Qac Qfm QeT Qcs7 QcSn QgG Qe9 Qaa QaR QN Qaq Qas QG Qaz QxS QbN Qbo QVO Qauw Qaut Qbq1 QaS QcI QagZ.
Import alist.
Import option.
Import Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ Qcpy Qae QaZ QcX QUI Qcq4 Qcq8 Qcq1 Qcpw Qf7 Qap Qzg Qd7C QfQ QHf QaR Qd7D QcqF QAT QXf QRY QaH QdO QyQ QaS Qad Qn9 Qkk Qqn QrL Qbq1 Qcs8 Qauw Qaut Qan Qa5n Qdr Qnh Qak QY Qd7E Qd8M QCb Qe9 QNF Qfe QaWS QcH Qaus Qdm Qah QbB Qdq QlW.
Import panLang.
Import panSem panProps.
Import Qczi Qd8M Qd7E Qd8N Qd8O.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qd9W.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
 
Lemma YkiJ {F}(s t en mid post last:state 64 F)(msg packet stop frame:word 64)O:mapped s ->reached Ybf s YkN post ->Yl post=Yl mid ->Ya post(strlit "out")packet ->Ya post(strlit "frame")frame ->evaluate(YkN,post)=(Some(panSem.Return(ValWord packet)),last) ->Yl t=Yl last ->w2n msg+176<=w2n packet ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->w2n YG<=w2n msg ->
(forall i,i<12 ->memory en(packet+n2w(8*i))%w=Word(n2w 0)) ->Yjee en mid packet stop frame O ->Yj mid packet 16=Yj en packet 16 ->Yj t packet 24=Word(n2w 0) ->Yj t packet 16=Word(n2w 0).
Proof.
intros M ResultAt Post Out Named Result Final Room Layout Span96 Front Zero(Record&_&Facts)Kept Pub.
pose proof(table_heap_span _ _ _ _ Layout)as Span.
pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(w2n Yz)with 2952790016 in Span;change scratchStart with 2952790016 in Lo.
assert(Small:forall b i,w2n b+i<18446744073709551616 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i I;apply Yq;exact I).
assert(Apart:YjeQ frame packet).
{ intros i j I J Eq;apply(f_equal w2n)in Eq.
rewrite !Small in Eq by(destruct I as[<-|[<-|[<-|[]]]];lia).
destruct I as[<-|[<-|[<-|[]]]];lia. }
pose proof(path_mapped _ _ _ _ M ResultAt)as Mp.
pose proof(YjeV post last packet frame _(proj1 Mp)Out Named Apart Result)as Fields.
assert(Pm:memory post=memory mid)by exact(f_equal(@memory _ _)Post).
assert(Tm:memory t=memory last)by exact(f_equal(@memory _ _)Final).
unfold YjeR,Yj in Fields;rewrite Pm,<-Tm in Fields;fold(Yj mid frame 160)(Yj t packet 16)(Yj t packet 24)
(Yj mid frame 88)(Yj mid frame 136)(Yj mid packet 16)(Yj mid packet 24)in Fields.
destruct Fields as[(Quiet&_&Del)|(Same&_)].
- exfalso;destruct(Facts Quiet)as(hp&_& (tab&Slot&Table) &_).
destruct Table as(k1&k2&k3&k4&k5&k6&k7&_&_&_&_&_&_&_&_&_&_&_&_&_&Hold&_).
rewrite Slot,Pub in Del;apply(f_equal(fun v=>match v with panSem.Word x=>x end))in Del;cbv beta iota in Del.
destruct(Hold 0 ltac:(lia))as(H0&_);rewrite<-Del in H0.
vm_compute in H0;exact(H0 eq_refl).
- rewrite Same,Kept;exact(Zero 2 ltac:(lia)).
Qed.
End QdKg.
Module QdKh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import lemmas.
Import QmT QiV Qdg Qhm Qe8 QuT.
Import finite_map.
Import extra.
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac Qaus QtA Qag.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import QaA QaB QfM QbpA Qar QY QT Qa2 QU Qca Qbc Qe6 Qav QbF Qba Qaj QaM Qbx Qa1 QQ QiV QcH QaK QmJ Qbr Qab Qai Qav6 QFP QbB Qaf QbnR QJ QaV QJ6 Qo9 Qac Qfm QeT Qcs7 QcSn QgG Qe9 Qaa QaR QN Qaq Qas QG Qaz QxS QbN Qbo QVO Qauw Qaut Qbq1 QaS QcI QagZ.
Import alist.
Import option.
Import Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ Qcpy Qae QaZ QcX QUI Qcq4 Qcq8 Qcq1 Qcpw Qf7 Qap Qzg Qd7C QfQ QHf QaR Qd7D QcqF QAT QXf QRY QaH QdO QyQ QaS Qad Qn9 Qkk Qqn QrL Qbq1 Qcs8 Qauw Qaut Qan Qa5n Qdr Qnh Qak QY Qd7E Qd8M QCb Qe9 QNF Qfe QaWS QcH Qaus Qdm Qah QbB Qdq QlW.
Import panLang.
Import panSem panProps.
Import Qczi Qd8M Qd7E Qd8N Qd8O Qb3s QEx QzF QPV QcG8 Qab Qtl QaC QbD Qpc.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd9e.
Lemma YkiK {F}(s t:state 64 F)base ret:Ya s(strlit "out")base ->Ybh s ->w2n base+96<=dimword 64 ->evaluate(Ys6,s)=(Some(panSem.Return ret),t) ->Yj t base 16=Yj s base 16.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YWh ->scalar_field[]e).
{ intros d e H;cbn[YWh List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRh _ _ _ _ _ Out Empty Flds Run)as(_&Keep).
apply Keep;intros d e D Eq.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YWh List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem YkiL {F}(s t:state 64 F)msg packet:code s=Yh ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word(n2w 0) ->Yo s packet ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route stop ls rt dep v,reached Ybf s YdG route/\reached YdG route create_branch route/\
Ya route(strlit "msg")msg/\Ya route(strlit "out")packet/\
w2n msg+176<=w2n packet/\table_heap_frame s route packet stop/\w2n packet+96<=w2n stop/\
(forall i,i<12 ->memory route(packet+n2w(8*i))%w=Word(n2w 0)) /\
QJ.entry_call route(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt/\
evaluate(Yi guestFn_account_deployable,set_locals ls(dec_clock route))=(Some(panSem.Return v),dep) /\clock t<=clock dep/\
((Ybh dep ->Yj t packet 16=Yj dep packet 16) \/creation_result route t dep msg packet).
Proof.
intros C Msg Region Cell Top Run.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route YoK Yho s YdG route)in Steps.
destruct(YPY s route YdG msg _ C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQD(strlit "out")YdG ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
pose proof(Yerr route last msg _ Arg Read E)as Guard.
pose proof(YP _ _ C _ _ Visit)as Cr.
destruct(YjU _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
assert(Ticks:clock t<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;exact T).
destruct Region as(hp&fp&sp&Arena&Ordered&Room0).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H,Top;rewrite Top in H;now injection H. }
subst hp.
destruct(YK8 s route YdG packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
pose proof(Yjec s route YdG packet fp sp C Arena Ordered Steps)as Zero.
set(stop:=Yab packet(n2w 96))in*.
pose proof(proj1 Ptrs:Yo route stop)as TopR.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true;journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
exact(Yz9 key(Reflected key In)s route YdG packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbD _ _ _ _ Visit).
- exact(QQw.reached_byte_order _ _ _ _ Visit). }
assert(Room96:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
pose proof E as E0;rewrite(proj2 Yq1)in E.
set(sel:=If YLm create_branch YJM)in*.
assert(Route:evaluate(sel,route)=evaluate(create_branch,route)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel YkN,route)=(Some(panSem.Return(ValWord packet)),last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
assert(Left:reached YdG route create_branch route).
{ rewrite(proj2 Yq1);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ Guard). }
destruct(evaluate(create_branch,route))as[r post]eqn:Make.
assert(Good:finishes r).
{ destruct r as[r|];[|now left].
destruct(evaluate(create_branch,route))as[r0 p0]eqn:X in Make;injection Make as -> ->.
injection E as ->_;right;exists(ValWord packet);reflexivity. }
destruct(YjjP route post r Cr Make Good)as(ls&rt&dep&v&u&Enter&Body&Sh1&Sh2&Tail& ->).
set(after:=set_var(strlit "dep")v(set_locals(locals route)dep))in*.
assert(Ea:reached create_branch route(Yi guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
assert(Td:clock t<=clock dep).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Left Ea)))as T;rewrite Run,Body in T;exact T. }
assert(OutA:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(MsgA:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg).
exists route,stop,ls,rt,dep,v.
refine(conj Visit(conj Left(conj Arg(conj Out(conj Room0(conj Layout(conj Span(conj Zero(conj Enter(conj Body(conj Td _))))))))))).
destruct(YjjR after u r Tail Good)as[(w& -> &Stores)|(-> &Step&Call)].
- left;intro Empty;injection E as -> <-.
transitivity(Yj u packet 16);[exact(f_equal(fun m=>m(packet+n2w 16)%w)(f_equal(@memory _ _)Final))|].
exact(YkiK after u packet _ OutA Empty Room96 Stores).
- right;cbn iota in E.
set(post:=YcQ route u(strlit "dep"))in*.
destruct(YbCt post last _ E)as(o&frame&Wo&Fr).
destruct(Yrh _ _ _ _ _ Call)as(vals&p&binds&sh&ret&m&A&L&Exec& ->).
assert(Ca:code after=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)Cr)).
assert(D:FLOOKUP Yh(strlit "process_create_message")=Some([(strlit "msg",One)],(Yi guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Ca D L)as ->.
assert(Value:ret=ValWord frame).
{ unfold post,Ya,YcQ in Fr;cbn[set_locals locals]in Fr;rewrite FLOOKUP_pan_res_var_thm in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;injection Fr as ->;reflexivity. }
subst ret.
assert(Mc:Ya(set_locals binds(dec_clock after))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in MsgA;rewrite MsgA in A;injection A as<-.
unfold lookup_code in L;rewrite Ca,D in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as LocalShape _;rewrite<-LocalShape;reflexivity. }
exists(set_locals binds(dec_clock after)),m,frame,post,last.
split.
{ eapply Yn;[exact Left|].
rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact Body|exact Sh1|exact Sh2]]|exact Step]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(YET _ _ _ _ _ Call). }
split;[reflexivity|split;[exact Mc|split;[exact Exec|]]].
split.
{ rewrite(proj2 Yq1);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel YkN route post Route). }
split;[reflexivity|split;[|exact(conj Fr(conj E(conj Final Ticks)))]].
unfold post;apply YcI;[discriminate|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact OutA.
Qed.
End QdKh.
Module QdKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qgf Qar QT QbF QHa QaU QQ QcH Qab QdT Qao QJ Qckr QcN QiL QN Qam QadP Qcu.
Import alignment.
Import HostMemory.
Import Qchs QuN Qxq Qdz QJq Qcks QcL1 QfM QcI QhD Q2F Qr8 QTV QCY Qckv QciM QAo QkZ Qny Qax Qbj QcG5 QHI Qckw Qckx Qckq.
Import QbQR QcH QJ Qaf QT QN QcR Qa2 Qg2 Q5z QaF Qak QaG QQ QG Qaa Qab Qbo Qae Qap Qad QavS Qbn QaU QZ QbG QtW Qdj ProtectedGlobal QU.
Import QOv Qbu Q74 QdN Qah Qac Qao QDU QbQT Qcko QbQS QY Qjn.
Import extra.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Import SourceSemantics.
Import Qckm QuN Qckp QcG8 Qai QaF QcR Qaj.
Import QHa QcZG Qckp Qckz Qckx Qcko QbQR Qckq Qd2R QcZ6 Qcl QcP Qabu Qczv Qczu Qd0P Qd0Q Qd0n Qd0o Qd0p Qd0q.
Import Qd0s QVO QZ1.
Import Qd0t QI5 QbJn QaEz QbC QaT QaF3 QbPk QczS Qcm8 QczR QcG Qdx Qco Qmd Qcn QcyR QczT QczU QczV QwC Qj7 QhH QlS Qb9 QcF QaH Qa3 Qiv Qcj Qa9 QaW Qbd QbL Qax QfE Qfl QaS Qc4 QaI Qczk Qczl Qcl1 Qclj Qckk Qb5t Qb5x Qcl0 Qczn Qchs Qfo QcSP Qxq Qd2O Qd2P.
Import Qcz0 Qczp QciI QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg Q00 Qyd QY4 QOH QT1 Qyp Qi0 QRC QrE QqG QyM Qcc QAX Qn3 Qbu QvW Qga QP4 QqS QCK Qb4 Qdt QSR QbP QbY Qa2 Qky Qav QiG Qaj QfG Qdj Qe2 Qwu Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QR4 QAp Qwh QJh QIG Qn1 QeJ Qic Qcb Qe9 QM2 QG QdL Qbf Qu0 QMG Qd2a Qby Qbs Qcm QcI QnM Qmm Qls Qa7 Qlg Qxt QoO QmJ QUv QWl QdG QUq Q9B QZg QMY QaL Qiz Qak QaG QbG QaD QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq QkT QgI QRP Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6 Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG QcPp QcVG Q5j QmA Qey QMn QM5 Qct Qa8 QeH Qan Qn4 QoH QYw QdW Qas QYl Qczg Qcyz QcTE Qczb QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QTL QYY Q6S QT9 Qnp Qj6 QlA Qbz QaM QRI Qcm7 QczQ Qczh Qczj Qczm Qczr QcyS Q75 Qcu8 QeT Qb2 Qt1 Qbr QiV Qczt QdC Qd0u QuA Qcsp QczW Qaut QbNa QmQ Qd0v Qd1l Qd24 Qd2U Qd2T Qd2N Qd2R Qd2V Qd2P Qd0r Qd1q Qd2M Qd2W Qd2Q Qd2J Qd2X Qd1k Qd2b Qd2I Qm4 QOm QCR Qd2Z Qd2e Qczi Qd2c Qd2f Qd2g Qd2v Qd2u Qd2w Qd2Y Qchu.
Import QaJ FrameIterationWork.
Import Qf5 Qb5x QmY QbD QaK Qcr Qms QoF Qb5t Qpq Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaf Qat QaE Qiu QciC QciD Qb8n QhU QIq QkN QSK QHa Qxq QdT QfO QcZD QcYt QcYu Qqb Qb8k QiL Qam QadP QciG Qchs QciH QcZF QciE QcUz Qxr Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde Qclg Qcli Qcl1 QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 QaA QbF Qaz Qb0 QbV.
Import Qb3 QbiW QbiV QbiX QbQW QY QT QU QZ Qap Qbg QaF QQ Qvd Qab QdB QJ QaV Qah QCY QcN Qaa QaR Qaq QmR Qae Qbo Qcu Qad QciM QMv QciN Qse QMI Qag Qij QciO Qckm QuN Qckv QJq Qod QlS Qac Qar QhD Q2F Qckw QN Qckz Qcl0 Qckq Qckx Qcky Qdz Qcks Qcku QcH Qao QcR QcG5 QaU QcjG QcJf Qgf QXo.
Import asm.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Import lemmas.
Import QcI QlS Qjp QeT QaI QaR.
Import Qn7 Qag Qa2 QU QmJ ProtectedGlobal Qaut QQ QY Qd6 Qan.
Import pan_commonProps.
Import Qchn QFP Qauw.
Import list.
Import Qcho Qchp Qbh.
Import QavS QadN QadO QadM QBZ Qdj QaF Qai Qap Qa2 ProtectedGlobal Qag Qfw QU QaB QG Qaf Qah Qac Qaa.
Import QuN QavU QcGl Qar QT QSK QHa Qxq QaU QQ Qab QdT Qao QJ QcZF QcZC QcN QN Qaq Qae Qam QadP Qcu Qb8j Qb4L Qb6 Qb4G QaS Qqz QRh Qchn Qchs Qay QkZ QUq Qg2 Qb8k QciH Qchx QAp QfO QcZD QiL QMG Qczo QaR Qayc QbP QbF QaA QiG QciC Qu6 Qad Qwh Qcl0 Qcl1 Qclj Qczp QciI Qd2t QWA Qdz QcyR Qd2x Qd2W QuA QxE Qk6.
Import SourceSemantics.
Import Qml Qay Qau QkR QPL QwB QWI QJP QVE QbW QmO QbC QdP Qa1 QDX Qdf Qmw QIW QJz QaT Qax QOt Qah4 Q7O Qbi QcG Qdx Qc4 Qmd Qcn Qxx QoO QvS Qat QaE Qco QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qi0 QcR QRC QrE QqG QyM Qcc Qam QAX Qn3 Qbu QvW Qga QP4 QCK.
Import Qb4 Qdt QSR QT QbY Qky Qbg QaF QfG QaK Qdj Qe2 Qwu Qbl Qjz QBZ QFP QQM Qeg QR4 QAp Qwh QJh QcN QIG Qn1 QeJ Qic Qcb Qe9 QM2 QG QdL Qcu Qlp QcQx QcPA Qk6 QxE QcUw Qw8 QcVo QcUq QaH Qcq1 QMI QMG QUv QWl QaU QdG QUq Qaq.
Import Q9B QZg QMY QaL.
Import Qak QaG QbG.
Import Qse QHN Q0z QSy QZR QtA QgJ QbmU QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH.
Import Qn4 QoH.
Import QYw QdW Qas QYl Qcyz QczW QcTE Qczb QPE Qcyv Qa4 QXW QTL QYY Q6S QT9 Qnp QfO Qj6 QlA.
Import QRI Qcm7 QczQ Qczh Qczi Qczj Qczm Qczr QcyS Q75 QiL QcJf QuN QaV Qgf Qcu8 QeT Qb2 Qt1.
Import Qczt Qod QdC Qd9U Qczs Qb6 QcqF Qcpy Qcpw Qby Qn0 QmJ Qauw Qaut Qd6p Qczg Qd8M Qd7E Qd8D Qd8N Qd8O Qd9T Qd9V Qd9W Qf7 Qd8P Qm3 QcI Qcq4 Qcq8 QCb Qd9e QbQW Qd2a Qd9f Qd2u Qd2v Qd2x Qd2f Qd9j Qd9X Qd9Y Qd9c Qd9d Qd9b Qc7.
Import QlM QdA Qfu QiY QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 QAc QBJ Qzp Qd9 Qbw QDG QB7 QbX Qbt QzF Qmt QcH QEt Qaa QaM Q2J Qzz QaCr QaCs QpN Quk Q50 Qhm Qe8.
Import Qvu Qbz QPV QEx Qch Qc8 QaI Qap Qcz Qab Qan Qao Qai QaQ Qaj Qav QjG Qiz QcoD Qo9 Qw3 Qdg Qdm Qaw QC0 Qkr Qeb QayM Qfw QFL QxN QbP QjF Qag QbF QiG QQw QaX QaN QQ QiV QdJ Qfn QmT Qbr QuT QJ Qc0 QN Qae Qbo Qbf QtD Qad QrL QA9 QYi Qb33 QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah QcGP QcGr QOm QZ QY QU Qtn QcGD.
Import panSem.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs QDD Qaz.
Import Ast HostMemory.
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf Qm1 Qla Qas Qab.
Import finite_map alist.
Import QN QT QJ Qax Qao Qcl Qb4 QaK QdM QG Qam QcP QgE QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qhi Qah Qnh QoL Qak Qbb QQ QoV QbB QmT Qdr QiY QdU QaL Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe QHr Quk Qw3 Qgo QbT QcoF QcoE QwJ QagX QCR QiL QRv QcoG Qd9o Qd9p Qd9q QcoH QGy QvS Qaf Qaq QcI QiV Qa4 Qt1 Qey Qer Qej QdF Qh6 QlA Qj6 Qas QaI Qa9 Qad QaQ Qpf QcyS Qbr Qlg Qxt QoO QmJ QcoX Qd0v Qd1k Qd0r QczW Ql7 Qm3 Qn0 QcGN QvJ QJi Qag Qa7 QeH Qdz Qij QhH QlS Qfo QiI QcIC QmR QdB Qchn QeT Qfm Qod QdC Qbs Qf0 Qcm Qan QgF Qb8 Qea QaH QmQ Qczt.
Import Qcpq Qcpo Q8E Qcps Q9T Q8B QcqU QcqT Qbv Qcd Qa6 Qf7 Qb8 QlS QcI Qv1 QcqR Q82 Qd6q.
Import Qd6r QcqF QcqI Qef Qcq4 Qcq8.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv QzF QbD QcJ.
Import QEx Qa0 Qpc QPV QaF1 QaF0 Qad QaF2 QgO QG QMQ QbG Qaj QgM QfZ QcH Qac Qaf Qae QsC Qav QaP.
Import ffi.
Import Qbr QC0 QuT QmJ QiV QdJ QmT QrL QA9 QYi QiT Qfn QaX QaN QaB Qfv Qam Qbf Qae Qbo QbP QjF QaV QaK QcJ QPV QY QQw QU Qab QZ Qau Qad QQ QG QN QT QJ Qaf Qaa Qac Qaus QtA Qag.
Import words alignment.
Import QaA QaB QfM QbpA Qar QY QT Qa2 QU Qca Qbc Qe6 Qav QbF Qba Qaj QaM Qbx Qa1 QQ QiV QcH QaK QmJ Qbr Qab Qai Qav6 QFP QbB Qaf QbnR QJ QaV QJ6 Qo9 Qac Qfm QeT Qcs7 QcSn QgG Qe9 Qaa QaR QN Qaq Qas QG Qaz QxS QbN Qbo QVO Qauw Qaut Qbq1 QaS QcI QagZ.
Import alist.
Import option.
Import Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ Qcpy Qae QaZ QcX QUI Qcq4 Qcq8 Qcq1 Qcpw Qf7 Qap Qzg Qd7C QfQ QHf QaR Qd7D QcqF QAT QXf QRY QaH QdO QyQ QaS Qad Qn9 Qkk Qqn QrL Qbq1 Qcs8 Qauw Qaut Qan Qa5n Qdr Qnh Qak QY QCb Qe9 QNF Qfe QaWS QcH Qaus Qdm Qah QbB Qdq QlW Qczi Qd8M Qd7E Qd8N Qd8O Qb3s QEx QzF QPV QcG8 Qab Qtl QaC QbD Qpc Qd9n Qd9f Qd9e Qd9r Qd9b Qd9s Qu2 QZO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x QGm Qv1 QSE Qd6r.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import Qd9t QdKg QdKh QdKf.
Theorem YkiM input ctxt s0 k lower(site ret:S)els msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->Yjj9 start(lower+1) ->YjjA start(lower+1) ->YkiH start(lower+1+1+1+1) ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->let e:=set_locals els(dec_clock site)in
Ya e(strlit "msg")msg ->YpF e msg ->Yj e msg 24=Word(n2w 0) ->Yo e packet ->evaluate(Ybf,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->Yjk9 start(lower+1+1+1+1) ->Yj ret packet 24=Word(n2w 0) ->Yj ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor Kept Rsc Enter e Me Region Null Top Run Time Kept24 Cell.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae _ _ _ D)as Base.
assert(At0:reached QG.entry_call start Ybf e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At0)as Mape.
destruct(YkiL e ret msg packet(proj1 Mape)Me Region Null Top Run)as(route&stop&ls&rt&dep&v&AtR&ToB&Mr&Outr&Room&Layout&Span&Zero&EnterD&RunD&Td&Kind).
pose proof(Yn _ _ _ _ _ _ AtR ToB)as VisB.
pose proof(Yn _ _ _ _ _ _ At0 VisB)as Rb.
pose proof(path_mapped _ _ _ _ M Rb)as Mroute.
assert(Sub:reached create_branch route(Yi guestFn_account_deployable)(set_locals ls(dec_clock route))).
{ rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]. }
assert(Empty:Ybh dep)by exact(Ytt _ _ dep _(strlit "evm_empty")
(Yez _ _ _ _ _ _ _(strlit "evm_empty")D(Yn _ _ _ _ _ _ Rb Sub) (or_introl eq_refl))RunD).
pose proof(range_payload_package input ctxt s0 k lower D U P Rest)as Pack.
pose proof(YL3 start(lower+1)M Base U P)as Sources.
destruct(Yjk2 input ctxt s0 k(lower+1)route msg packet ls rt v dep D U P Sources Pack Rb Mr Outr EnterD RunD ltac:(lia))as(Fit&KeepD).
pose proof(w2n_lt Yz)as Limit.
assert(Off:forall i,i<=88 ->w2n(packet+n2w i)%w=w2n packet+i)by(intros i I;apply Yq;lia).
assert(Route16:Yj route packet 16=Word(n2w 0))by exact(Zero 2 ltac:(lia)).
assert(Dep16:Yj dep packet 16=Word(n2w 0)).
{ rewrite<-Route16;unfold Yj;apply KeepD;unfold YB;rewrite Off by lia;lia. }
destruct Kind as[Coll|(c&mid&frame&post&last&ToC&FrC&Mc&Exec&Post&FrPost&Out&Named&Results&Final&Ticks)].
{ rewrite(Coll Empty);exact Dep16. }
pose proof(Yn _ _ _ _ _ _ AtR ToC)as VisC.
pose proof(Yn _ _ _ _ _ _ AtR Post)as VisPost.
pose proof(YaO _ _ _ _ VisC)as Tm;rewrite Run,Exec in Tm;cbn[snd]in Tm.
assert(Mid16:Yj mid packet 16=Yj route packet 16).
{ rewrite Route16,(Kept site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yj in*;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);exact Dep16. }
assert(Mid24:Yj mid packet 24=Yj route packet 24).
{ rewrite(Kept24 site els msg packet c frame mid Rsc Enter Me Top VisC Mc Exec ltac:(lia)).
unfold Yj;rewrite(f_equal(@memory _ _)FrC:memory c=memory dep);apply KeepD;unfold YB;rewrite Off by lia;lia. }
destruct(Yjjt input ctxt s0 k lower site c mid els msg packet frame D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits High Cursor
Rsc Enter Me Top VisC Mc Exec ltac:(lia))as(Rec&Low&Package).
assert(HeapC:exists hc,Yo c hc/\w2n stop<=w2n hc<=w2n Yz).
{ destruct(Yhw(Yi guestFn_account_deployable)(set_locals ls(dec_clock route))dep(w2n stop)v(proj1 Mroute)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ stop(conj(table_heap_after _ _ _ _ Layout)(conj(N.le_refl _)(proj2(table_heap_span _ _ _ _ Layout)))))RunD)as(h&H&L1&L2).
exists h;split;[unfold Yo;rewrite(f_equal(@globals _ _)FrC:globals c=globals dep);exact H|exact(conj L1 L2)]. }
destruct HeapC as(hc&Hc&StopHc&HcLim).
destruct(classic(Yj mid frame 160=Word(n2w 0)))as[Good|Bad].
- destruct(Package Good)as(bs&tx&fence&first&front&hp&owns&rr&item&Front& (_&_&_&_&Pub&_) &_).
pose proof(N.le_trans _ _ _ StopHc(Front hc Hc HcLim))as StopFront.
pose proof(Yjk8 mid frame front stop hp _ StopFront Pub)as Fp.
exact(YkiJ e ret route mid post last msg packet stop frame(Yjeg owns msg item)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero(conj Rec(conj Mid24(fun _=>ex_intro _ hp Fp)))Mid16 Cell).
- refine(YkiJ e ret route mid post last msg packet stop frame(fun _ _=>True)Mape VisPost FrPost Out Named Results Final Room Layout Span Low Zero _ Mid16 Cell).
exact(conj Rec(conj Mid24(fun G=>False_ind _(Bad G)))).
Qed.
End QdKi.
Module QdKj.
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0 Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 Qlp QcQx QcPA Qk6 QxE QcUw Qw8 QcVo QcUq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyv Qcyw QcGV QgE Qej.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qcm7 QczQ Qczh Qczi Qczj Qczm Qczr QcyS Q75 QiL QcJf QuN QaV Qgf Qcu8 QeT Qb2 Qt1 Qbr QiV Qczt Qod Qdz Qag QdC Qmi Qd9U Qczs Qb6 QcqF Qcpy Qcpw Qby Qn0 QmJ Qauw Qaut Qd6p Qczg Qd8M Qd7E Qd8D Qd8N Qd8O Qd9T Qd9V Qd9W Qf7 Qd8P Qm3 QcI Qcq4 Qcq8 QCb.
Local Definition sourceBase:N:=2701131776.
Local Definition scratchStart:N:=2952790016.
Local Definition scratchEnd:N:=2965299200.
 
Local Ltac number c:=is_const c;let T:=type of c in unify T N;first[unify c 2952790016;change c with 2952790016 in*|unify c 2965299200;change c with 2965299200 in*|unify c 2701131776;change c with 2701131776 in*].
Local Ltac numbers:=change(w2n Yz)with 2952790016 in*;repeat match goal with|-context[?c]=>number c|H:context[?c]|-_=>number c end.
Local Ltac lia:=first[Lia.lia|numbers;Lia.lia].
Import Qd9X QdKg.
Local Example open_keeps_heap_top:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")10)Yfv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkiN input ctxt s0 k lower(sc ret:state 64 HostMemory.HostMemory)els msg ptr packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YcP sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybf els One ->let e:=set_locals els(dec_clock sc)in
Ya e(strlit "msg")msg ->YpF e msg ->Yj e msg 24=Word ptr ->sourceBase<=w2n ptr ->Yo e packet ->evaluate(Ybf,e)=(Some(panSem.Return(ValWord packet)),ret) ->lower+1+1+1+1<=clock ret ->
 
(forall bo arr pl rows n bs ws key tx log buf dir floor fence first stop p child front s z x y head finish out,reached QG.entry_call start Yay p ->QPE.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->Yo p front ->Yjic p s z x y head finish out ->lower+1+1+1+1<=clock finish ->Yjid bs tx msg fence first front pl bo arr log buf packet head) ->Yj ret packet 24=Word(n2w 0) ->Yj ret packet 16=Word(n2w 0).
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter e Msg Region Cell Low Top Run Time Rows Pub.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybf e)by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yjit e ret msg ptr packet(proj1 Me)Msg Region Cell Low Top Run)as(w&lw&mid&frame&post&res&brim&Route&Mw&WP&Men&Body&Post&FrPost&Out&Results&Final&Room&Layout&Span96&Zero&Named).
set(en:=set_locals lw(dec_clock w))in*.
pose proof(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Route)WP)as Down.
change(reached Ybf e Ycj en)in Down.
pose proof(Yn _ _ _ _ _ _ At Down)as Ren.
destruct(YjLL en mid msg frame(YP _ _(proj1 M)_ _ Ren)Men Body)as(o&ls&rt&child&t&last&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrMid& ->).
set(p:=set_var(strlit "child")(ValWord frame)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Down EP))as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(evaluate_clock _ _ _ _ Tail)as Tl.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ Down EP))as Te.
assert(Tp:lower+1+1<=clock p)by lia.
assert(Tsc:lower+1+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
pose proof(YMI input ctxt s0 k sc lower D U P Systems Txs Rest Rc Tsc)as Facts.
destruct(YKW input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YDv start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mi&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mi,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YRd input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjLM input ctxt s0 k lower sc els w lw o ls rt frame t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Mo Mso Ent Open
EP ltac:(change(lower+1+1<=clock p);lia) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&pk&stop&Pk&OpenS& (Order&ChildLinks) & (b&Rb&_&Pl) &Ts&Dir&Later).
assert(pk=packet)by(pose proof(eq_trans(eq_sym Pk)Top)as E0;injection E0 as E1;exact E1).
subst pk.
change(QPE.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p frame)in OpenS.
destruct(Y5L input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
pose proof(eq_trans(eq_sym Ts)Ts1)as E1;injection E1 as<-.
assert(dir1=dir).
{ destruct Later as(_&_&_&Names);pose proof(Names(strlit "bal_accounts")ltac:(cbn;tauto))as Nd.
pose proof(eq_trans(eq_sym(eq_trans Nd DirS))Dir)as E;now injection E. }
subst dir1.
 
assert(WsN:exists world,FLOOKUP(globals p)(strlit "ws")=Some(ValWord world)).
{ destruct OpenS as(_&_&_&_& (_& (w9&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w9;exact Wn. }
destruct WsN as(world&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun _ _=>True)world bs).
assert(Clear:@QczQ.reads_clear W bs tx msg p)by(intros h9 os fs wrs _ _ _ _ r _ _ b9 len c9 k9 Pc;destruct Pc).
assert(Bounds:forall b9 len,@read_piece W b9 len ->88<=w2n b9/\24<=len/\w2n b9+len<=w2n tx)by(intros b9 len Pc;destruct Pc).
assert(Kept:@reads_kept W log(@QczQ.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b9 len Pc;destruct Pc|split;[intros b9 len a Pc;destruct Pc|split;[exact Wn|]]].
destruct OpenS as(_&_&_&_& (((h9&_&_&_&_&_&_&_&_&_&_&_&BsN&_) &_) &_) &_);exact BsN. }
 
pose proof(table_heap_after _ _ _ _ Layout)as Brim.
assert(FrontAt:Yo p brim).
{ unfold Yo in Brim|-*.
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord brim));rewrite(YbI(strlit "heap_ptr")_(Ybx(strlit "heap_ptr")10)Yfv open_keeps_heap_top(set_locals ls(dec_clock o))t _(proj1 Mobs)Open).
change(FLOOKUP(globals o)(strlit "heap_ptr")=Some(ValWord brim));rewrite(f_equal snd Mo:globals o=globals en);exact Brim. }
pose proof OpenS as(Places&_&_&Slots&_).
pose proof(eq_trans FrPost FrMid)as Fr.
assert(Lower:w2n YG<=w2n msg).
{ pose proof OpenS as(_&_&_&_& ((Gp&_) &_) &_).
pose proof Places as(_&_&PlLo&PlBs&KBo&KArr&ArBuf&BufTx&_&BsKey&_).
pose proof Gp as(_&_&_&_&_&_&_&TxHi&TxFe&FeMsg&_).
clear -PlLo PlBs KArr ArBuf BufTx BsKey TxHi TxFe FeMsg;lia. }
assert(PacketKept:Yjii p packet(lower+1+1+1+1)).
{ exact(@Yjij W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p frame
D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)). }
assert(Keep:forall q,q=16 \/q=24 ->Yj mid packet q=Yj en packet q).
{ intros q Q;pose proof Room as RoomE;pose proof Span96 as SpanE.
assert(TopLow:w2n brim<=scratchStart)by exact(proj2(table_heap_span _ _ _ _ Layout)).
assert(Slot:w2n(packet+n2w q)%w=w2n packet+q)by(apply Yq;pose proof(w2n_lt brim);lia).
destruct(YWT input ctxt s0 k o ls rt t frame lower D U P Ro Ent Open
ltac:(change(lower+1+1<=clock t)in Tp;lia)msg Mso ltac:(lia))as(_&HeapT).
unfold Yj.
transitivity(memory last(packet+n2w q)%w);[exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal(@memory _ _)FrMid))|].
transitivity(memory p(packet+n2w q)%w).
- exact(Yjik input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p last frame
D U P Seeds Rp OpenS Tail ltac:(lia) (fun s z x y head finish out Route Late=>PacketKept s z x y head finish out Route ltac:(lia))_ ltac:(split;rewrite Slot;lia)).
- change(memory t(packet+n2w q)%w=memory en(packet+n2w q)%w).
rewrite HeapT by(rewrite Slot;lia);exact(f_equal(fun m=>m(packet+n2w q)%w)(f_equal fst Mo:memory o=memory en)). }
pose proof(Keep 16 ltac:(auto))as Kept16;pose proof(Keep 24 ltac:(auto))as Kept24.
assert(Rec:YH frame)by exact(proj1(proj1 Slots)).
assert(Tables:Yj last frame 160=Word(n2w 0) ->Yjin bs tx msg fence first brim last frame/\Yjil last bs tx msg fence first packet/\Yjim last bs tx msg fence first brim frame/\Yjio last brim frame).
{ intro Good.
exact(@Yjis W input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop brim p last frame
D U P Seeds Setters Auth Transfers Roots Debits Rp OpenS Clear Bounds Kept Order ChildLinks(Area p Later)Tail ltac:(lia)FrontAt(fun s z x y head finish out Route T=>Rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p frame brim s z x y head finish out Rp OpenS FrontAt Route T)Good). }
destruct(classic(Yj mid frame 160=Word(n2w 0)))as[Good|Bad].
- assert(GoodL:Yj last frame 160=Word(n2w 0))by(unfold Yj in Good|-*;rewrite<-(f_equal(@memory _ _)FrMid:memory mid=memory last);exact Good).
destruct(Yjiy last mid bs tx msg fence first brim frame FrMid(proj1(Tables GoodL)))as(w0&item&owns&hp&Cache&Own&_&Fp&_).
exact(YkiJ e ret en mid post res msg packet brim frame(Yjeg owns msg item)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero(conj Rec(conj Kept24(fun _=>ex_intro _ hp Fp)))Kept16 Pub).
- refine(YkiJ e ret en mid post res msg packet brim frame(fun _ _=>True)Me Post FrPost Out Named Results Final Room Layout Span96 Lower Zero _ Kept16 Pub).
exact(conj Rec(conj Kept24(fun G=>False_ind _(Bad G)))).
Qed.
End QdKj.
Module QdKk.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT Qdg QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qav Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz QaM Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP QaC Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QbN QgO QbE QgM QfZ Qck Qfk QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QED QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qao Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 QAm Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QNe QN Qaq QG Qae QxJ QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q82 Q7k Qd3U Qd3V.
Import QgF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qnv QuC Qd5p QRD QQn Qcrh Qod QTf QHh Qzw QLK QRI QST QIz Qur QpT QFE Qc0 Qdz QRx QrH Qic Qcb Qchn Qcu8 QPE Qv1 QCN Qu3 QGm QSE QZO QLH Qcrk Qd6o Qd6r Qd6v Qd6w.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdAR QdAh QdJ QdKf QdKi QdKj Qd6x QdAi Qd9t.
 
Definition YkiO(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower+13<=clock ret ->Yj ret out 24=Word(n2w 0) ->Yj ret out 16=Word(n2w 0).
Theorem YkiP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->Ym4 start(lower+1) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->Yjk9 start(lower+1+1+1+1+1) ->YkiH start(lower+1+1+1+1+1) ->YkiO start lower.
Proof.
intros D start(Transfers&Bank)Hist0 U P Vectors Clears Kept24 Kept16 sc els ret packet Rc Enter Body Tfin Del.
set(caller:=set_var(strlit "out")(ValWord packet)(set_locals(locals sc)ret)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YMI input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YKW input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaF _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLB start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaE _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YQD input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDv start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrh.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YDr input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGv input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGw input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as(Layout&_).
destruct(Later(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h9 G9;exact(Seeds h9 ltac:(lia))).
pose proof Layout as(Me&Region&Cell& [Zero|Else] &_).
all:assert(Visit:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
all:assert(HpE:Yo(set_locals els(dec_clock sc))packet)by(destruct(YAW _ ret(ValWord packet) (YP _ _(proj1 M)_ _ Visit)Body)as(q&E&H);injection E as<-;exact(proj1 H)).
- rewrite Zero in Cell.
exact(YkiM input ctxt s0 k(lower+1)sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)(Ynb start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1(YjmQ input ctxt s0 k(lower+1)D Hist0 U1 P1)(Yjlx input ctxt s0 k(lower+1)D Hist0 U1 P1)Kept16
Rc Enter Me Region Cell HpE Body ltac:(lia)Kept24 Del).
- refine(YkiN input ctxt s0 k(lower+1)sc ret els msg ptr packet D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)(Ynb start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Roots1 Debits1 Rc Enter Me Region Cell Else HpE Body ltac:(lia)_ Del).
intros bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 tx9 log9 buf9 dir9 floor9 fence9 first9 stop p child front s z x y head finish out Rp Open Hp Route Time.
refine(Qd9m.Yjjp input ctxt s0 k(lower+1)bo9 arr9 pl9 rows9 n9 bs9 ws9 key9 msg tx9 log9 buf9 dir9 floor9 fence9 first9 packet stop front p s z x y head finish out child
D U1 P1 Seeds1(Yix _ _ Setters)(Ynb start lower(lower+1)ltac:(lia)Auth)(Transfers _ U1 P1)Rp Open Route _ Hp).
destruct Route as(_&_&_&_&_&_&_&_&_&_&Run9);pose proof(evaluate_clock _ _ _ _ Run9)as Le;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import SourceSemantics.
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd6x.
Local Opaque evaluate Yh guestAst.
Theorem YkiQ input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->forall lower,lower<=clock start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkiO start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjK4 input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(YkiP input ctxt s0 k lower D Meter(YjZf start(lower+1)Meter)U P Vectors Clears(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)
(YkiI input ctxt s0 k(lower+1)D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1)).
Qed.
End QdKk.
Module QdKl.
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
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qdx QaG Qac QaL Qax QAt QYb QNI QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm Q1s QUI Qwa QaN Qkg Qc4 Qcps Qcpt Qcpu QED Qcq8 Qcq4 QaU QPw QagN QcqI QcqO QcqJ Qbu Qao QcqR QcqE Qds QacN QdN Qbg QacO QcqH QcqD QcqF QcqG QcqC Qa0 QPt QaV QcmS QcqU QcqQ.
Import QcqY Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg.
Import QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w QcqZ Qfm QdC Qea QlS Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w QNT Qac QlS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP QAt Qagf QcqB QWk QRb Qbw Qbj Qax QcqC Qkg QcqD Qb3D Qb8t.
Import Qcpy Qcpw Qcq1 Qcq8 Qcq4 Qfv QbJ Qji QdKP Q82 QcqZ Qzm QcqE QcqJ QcqO.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guestAst Yh.
 
Lemma YkiR(s v:S)out hp:mapped s ->Ya s(strlit "out")out ->Yj s out 16=panSem.Word(n2w 0) ->Yo s hp ->w2n hp<=w2n Yz ->caller_path YjAW YjAX v Y7W s ->Ya v(strlit "logs")hp/\Yj v hp 0=panSem.Word(Yab hp(n2w 24)) /\Yj v hp 8=panSem.Word(n2w 0) /\
exists top,Yo v top/\w2n hp+24<=w2n top<=w2n Yz.
Proof.
intros M Out Slot Hp Lim Path;rewrite YjAk in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qb8t.loaded_word s _ _ _ _(Ybe s _ out(n2w 16)Out)Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
set(s1:=set_var(strlit "logs")(ValWord(n2w 0))s)in*.
assert(G:eval s1 YjAh=Some(ValWord(n2w 1))).
{ unfold YjAh,s1;cbn[eval set_var set_locals locals lookup_kvar];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;rewrite G in Test.
change(evaluate(YjAi,s1)=(None,a))in Test.
destruct(Yrh _ _ _ _ _ Test)as(vs&pc&ls&sh&val&z&A&L&Run&Ea).
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj s1 _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YdL3(set_locals ls(dec_clock s1))z hp val(proj1 M)Hp Lim Run)as(esz&cap&_&_&Top& (Lo&Hi) & -> & (Fit&_) &C0&C8&_).
assert(Ha:Ya a(strlit "logs")hp/\memory a=memory z/\globals a=globals z)by(rewrite Ea;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]).
destruct Ha as(La&Ma&Ga).
assert(Hv:Ya v(strlit "logs")hp/\memory v=memory a/\globals v=globals a).
{ destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(YSE _ _ _ _ Last eq_refl)as ->.
destruct(Yb4a _ _ _ _ _ Status)as[Yes|No].
- destruct(YcY _ _ _ _ Yes)as(w&_&->).
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto].
- rewrite evaluate_eqn in No;injection No as<-.
split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact La|auto]. }
destruct Hv as(Lv&Mv&Gv).
split;[exact Lv|unfold Yj in*;rewrite Mv,Ma;split;[exact C0|split;[exact C8|]]].
exists(Yab(Yab hp(n2w 24))(esz*cap)%w).
split;[unfold Yo;rewrite Gv,Ga;exact Top|lia].
Qed.
Section Empty.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Hypothesis Writes:forall b len,Yhu bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Hypothesis After:w2n tx<=w2n out.
Hypothesis Own:Y7 caller bs tx msg fence first(fun p l=>p=out/\l=96).
Hypothesis Slot:Yj caller out 16=panSem.Word(n2w 0).
Let Y:=fun(b:word 64)(len:N)=>O b len \/(b=out/\len=96).
Lemma YkiS:w2n out+96<=w2n Yz.
Proof. pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit);pose proof(proj2(proj2(Fit out 96(conj eq_refl eq_refl))));lia. Qed.
Lemma YkiT:forall u,caller_path YjAS Y7W u Yb4 caller ->memory u(out+n2w 16)%w=memory caller(out+n2w 16)%w.
Proof.
pose proof YkiS as Room.
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:Y7 caller bs tx msg fence first Y).
{ refine(YdY caller bs tx msg fence first _ Y _(YM6 caller bs tx msg fence first O O(fun p l=>p=out/\l=96)_ Own)).
- intros b len[A|A];[now left|right;now right].
- exact(YdY caller bs tx msg fence first O _(fun b len A=>or_ind(fun H=>H)(fun H=>H)A)(proj1(proj2 P))). }
assert(L:Yrm Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(QcqZ.YjD4 O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
assert(PY:You Y ws item bs pl rows n bo arr tx log buf msg fence first caller)by exact(conj(proj1 P)(conj J(proj2(proj2 P)))).
pose proof St as(Scr&_&Early0&_).
assert(Off:w2n(out+n2w 16)%w=w2n out+16)by(apply Yq;pose proof(w2n_lt Yz);lia).
assert(Old:forall b len,Yy3 bo rcs j b len ->w2n b+len<=w2n out)by(intros b len B;pose proof(Writes b len(or_introl B));lia).
assert(Addr:QcqR.credit_address Y bs bo log caller rcs j(out+n2w 16)%w).
{ left;destruct Layout as((K1&K2) &_&_&LogTx&_).
split;[exists out,96;split;[right;split;reflexivity|split;[lia|split;[lia|unfold YB;rewrite Off;lia]]]|].
intros b len B;right;rewrite Off;pose proof(Old b len B);lia. }
intros u Path.
refine(YjB2 caller bo(out+n2w 16)%w(path_mapped _ _ _ _ M0 Root)(proj1 Early0)_ _ u Path).
- intros i In Eq.
assert(B:Yy3 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
pose proof(Old _ _ B)as Bad;rewrite<-Eq,Off in Bad;lia.
- intros p args _ Here w b ls rt r t At Same Enter E Finish.
unfold YjAy in*;rewrite<-Same.
exact(credit_memory Y ws item bs pl rows n bo arr tx log buf msg fence first L(proj1 World)start caller M0 Base Root Scr(prefix_query Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World L Ends)be0 rcs skey fee j(YjC0 Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller St)Early0(prefix_held Y ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World L Ends)PY p args Here _ Addr w b ls rt r t At Enter E Finish).
Qed.
Theorem YkiU:forall en,reached Yb4 caller(Yi guestFn_encode_receipt)en ->YjAq en.
Proof.
intros en At.
pose proof(path_mapped _ _ _ _ M0 Root)as Mc;pose proof YkiS as Room.
destruct(YjAf caller en Mc At)as(u&v&ls&rt&Up&V&Enter&Eq).
assert(Out:Ya u(strlit "out")out)by(unfold Ya;rewrite(path_local _ _ _ _ _ _ Up(proj1 YjAt));destruct Storage as(_&_&_&_& (Out&_) &_);exact Out).
assert(Floor:YjJ(Yky(w2n out+96))caller).
{ pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
destruct(Yph YjAS Yb4 caller u Y7W _(proj2 YjAt)
(proj1 Mc)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Up)eq_refl)as(hp&Hp&Low&Hi).
assert(Su:Yj u out 16=panSem.Word(n2w 0))by(unfold Yj;rewrite(YkiT u Up);exact Slot).
pose proof(path_mapped _ _ _ _ Mc(cut_path_reaches _ _ _ _ _ Up))as Mu.
destruct(YkiR u v out hp Mu Out Su Hp Hi V)as(Lv&_&C8&top&Ht&Fit&HiT).
pose proof(YP _ _(proj1 Mu)_ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")hp)by(rewrite Eq;exact(YjAg v hp ls rt Cv Lv Enter)).
assert(Front:w2n YG<=w2n out)by(destruct Layout as((K1&K2) &_&B1&B2&_&Fr&_);lia).
intros h Hh _.
assert(h=top)by(unfold Yo in Hh,Ht;rewrite Eq in Hh;change(FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord h))in Hh;rewrite Ht in Hh;now injection Hh);subst h.
exists hp;split;[exact Le|].
assert(Count:Ynl en hp=0).
{ rewrite Eq;change(w2n(Qby.Yaa(memory v)hp 8)=0);unfold Qby.Yaa;unfold Yj in C8;rewrite C8;reflexivity. }
pose proof(w2n_lt Yz)as Bound.
assert(Safe:forall i,i<=8 ->Ysl YG top(hp+n2w i)%w).
{ intros i I;split;[|left];rewrite Yq by lia;lia. }
unfold YD4,Yj9o;rewrite Count.
split;[exact(Safe 0 ltac:(lia))|split;[exact(Safe 8 ltac:(lia))|split;[split;[lia|intros i I;lia]|intros i I;lia]]].
Qed.
End Empty.
End QdKl.
Module QdKm.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yeu YbfH Ybf Yhl.
Import QdKe QdKk QdKl.
 
Theorem YkiV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YkhY start lower ->YkiO start lower ->forall caller,reached QG.entry_call start Yeu caller ->YkiG caller(fun _=>True).
Proof.
intros D start Ends U P Packets None caller At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae _ _ _ D)as Base.
destruct(YkiF start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(YdWC start _ ret out M Base In0 Run)as Sponge.
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&
(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&Writes) &After&Tables).
rewrite<-Eq in Storage,Pk,Tables.
exists out;split;[exact Out|split].
{ pose proof Tables as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
exists h;split;[exact Hh|split;[exact(proj2(proj2(Fit out 96(conj eq_refl eq_refl))))|exact Lh]]. }
split;[rewrite Eq;exact Sponge|].
intros _ en Re.
assert(Out1:o=out/\Yj caller out 24=panSem.Word del).
{ pose proof Storage as(_&_&_&_& (Out1&Cell&_) &_).
assert(E:o=out)by(unfold Ya in Out,Out1;rewrite Out in Out1;now injection Out1).
split;[exact E|rewrite<-E;exact Cell]. }
destruct Out1 as(-> &Cell).
assert(Late:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+1<=clock t)by(intros p s r t A E;pose proof(Ends p s r t A E);lia).
destruct(classic(del=n2w 0))as[Zero|Nz].
- assert(Slot:Yj caller out 16=panSem.Word(n2w 0)).
{ rewrite Eq;refine(None site ls ret out Rs Enter Run ltac:(lia)_).
rewrite Eq,Zero in Cell;exact Cell. }
exact(YkiU O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk Late Writes After Tables Slot en Re).
- exact(YkhX O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk Late Nz en Re).
Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
 
Theorem YkiW:covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->YkiG caller(fun _=>True)).
Proof.
refine(YkhR 14(fun input ctxt s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->YkiG caller(fun _=>True))_ _ _).
- refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
refine(YkiV input ctxt s0 k 0 D _ U1 P1(Ykha input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)(YkiQ input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1)).
intros p s r t A E;exact(YkhT 14 s0 k p s r t Late A E).
- intros input ctxt s0 k _ All caller At.
destruct(All(raised 14 caller)(YGx 14 _ _ _ _ At))as(out&Out&Floor&Sponge&Logs).
exists out;split;[exact Out|split;[exact Floor|split;[exact Sponge|]]].
intros Del en Re;exact(Logs Del(raised 14 en)(YGx 14 _ _ _ _ Re)).
Qed.
End Facts.
End QdKm.
Module QdKn.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QgO QbE QgM QfZ Qck Qfk QL5 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qam QiT QaeN QAd QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY Qag QRL Qan QaJ QbS Qs4 Qn5 QWq Qab QmQ Qb8 QNq QNe Qaq Qae QxJ QdD Qcz QSr Q3z QeT Qb7 Qa7 Qbi QiA Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q7k Qd3U Qd3V.
Import QgF QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai QaN Qao Qcl QaT Qax QaC QAm Qa4 QbN Qkj Qdg Qdm Qbr Qdx Qc4 QED QcqG QaI QaM Qcb QuC QyI Q82 Qaf QdJ Qe6 Qcph Qdq QQn.
Import Basic HostMemory.
Import QhT Qek Qel Qke Qoa Qni QDR QCk QyV QCf Qe4 Qim IRBackCapBuilderShift.
Import QdKP QdKQ QdKc QdKd QdKm QdKN QkE QpX QDi QbM QjZ QCt Qam Qcl Qax Qbi QaT Qao Qaa Qkj Qa4 QAm Qbp QdFq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yi guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",5200000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match YmC(Yjh receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:YmC(Yjh receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yi guestFn_logs_bloom)t ->QcT.YbM t(Yi guestFn_logs_bloom)5200000000000000000000) ->Yb2 enc en enc receipt_price.
Proof.
intro Bloom;refine(YW4 enc en _ 2(YIb enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yi guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yi guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ye1,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=YxP f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(YqQ enc_header enc_name)(functions guestAst)=true/\forallb(YaG(YhY enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Yfc out_mark enc_call calls_no_enc QG.entry_call=true) /\
YeY out_mark QG.entry_call=[Yeu] /\
(forallb(YaG enc_call later_calls)(functions guestAst)=true/\
forallb(fun p=>excludes_site enc_call later_calls p)(YeY YJd QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yh ->reached QG.entry_call start enc en ->exists caller,reached QG.entry_call start Yeu caller/\reached Yb4 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Yf2 enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Yfc out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfo _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc4 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YP _ _ C _ _ Ru)as Cu.
destruct(YkCy YJd _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(QiF.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(Yn _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc4 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaU enc_call later_calls Ex _ _ _ _(YP _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:Yjx enc receipt_price.
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(YkiW YcZ Yfy)));intros input ctxt s0 k(Facts&Callers).
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
End QdKn.
Module QFS.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QeO Qtb.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Lemma YkiX root(start:state 64 F)p q a b:floor_ok p=true ->Yb2 root start p a ->
(forall s u:state 64 F,mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s) ->Yb3 C root start q b ->Yb3 C root start(Seq p q) (1+(a+(b-C))).
Proof.
intros Ok P Less Q s Re M H r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))as Rp.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P s _ _ _ Rp M L Nt J)as Le;injection W as<-.
split;[|intro R;exact(proj2(YgT p s u _ Ok M H L R))].
unfold owed;destruct(resumes(Some z))eqn:R;[pose proof(proj1(YgT p s u _ Ok M H L R));change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|change(1+j+0<=1+(a+(b-C))+C*room s);lia].
- destruct(YaL YI q u)as[h Hw];rewrite Hw in W.
pose proof(P s _ _ _ Rp M L ltac:(discriminate)J)as X.
destruct(YgT p s u _ Ok M H L eq_refl)as(_&Hu);pose proof(Less s u M L)as Lt.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YQ _ _ _ _ L M)Hu _ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
 
Lemma YkiY root(start:state 64 F)key sh f args q a b:
(forall ps body rt,FLOOKUP Yh f=Some(ps,(body,rt)) ->Yb2 root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Yb3 C root start q b ->Yb3 C root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q s Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YgT _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Yb2 root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yh f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaL YI q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2);
[injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Rules.
 
Definition copy_name:mlstring:=strlit "acct_copy".
Definition YQ1(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,_),None))f[_]=>bool_decide(f=copy_name)|_=>false end.
Definition YkiZ:=match Yi guestFn_acct_copy with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma copy_decl:FLOOKUP Yh copy_name=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykia {F} (s u:state 64 F)p:YQ1 p=true ->mapped s ->evaluate(p,s)=(None,u) ->room u+1<=room s.
Proof.
intros Q M E;unfold YQ1 in Q.
repeat match type of Q with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Q end.
apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite copy_decl in L;destruct(andb _ _)in L;[injection L as Lb<- <-|discriminate L].
match type of E with context[evaluate(body,?en)]=>assert(Me:mapped en)by exact M;destruct(evaluate(body,en))as[o z]eqn:B;change(room s)with(room en)end.
rewrite<-Lb in B;clear Lb.
destruct o as[[]|];try discriminate E.
repeat match type of E with(if ?b then _ else _)=_=>destruct b;try discriminate E end;injection E as<-.
match goal with|-room ?x+1<=_=>change(room x)with(room z)end.
match type of B with evaluate(_,?en)=(Some(panSem.Return ?v),_)=>assert(Lt:Ysq(globals z)<Ysq(globals en))end.
{ refine(alloc_takes(strlit "b")One(panLang.Const(n2w 56))YkiZ _ z _(n2w 56)_ Me eq_refl _ B);[vm_compute;reflexivity|vm_compute;discriminate]. }
unfold room;lia.
Qed.
 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks:prog 64 ->option N.
Fixpoint copies(p:prog 64):bool:=match p with|Seq a b=>YQ1 a||copies a||copies b|If _ a b=>copies a||copies b|Dec _ _ _ b|DecCall _ _ _ _ b=>copies b|While _ b=>true|_=>false end.
Definition Ykib p:=uses rate p||copies p.
Definition Ykic k sh f l:option N:=match rate f with Some n=>Some n|None=>if floor_ok(DecCall k sh f l panLang.Skip)then prices f else None end.
Fixpoint paid_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>if Ykib p then match p with|Seq a b=>if YQ1 a then(if floor_ok a then plus(Some 1) (plus(plain a) (option_map(fun n=>n-C) (paid_quote fuel b)))else None)else plus(Some 1) (plus(paid_quote fuel a) (paid_quote fuel b))
|If _ a b=>match paid_quote fuel a,paid_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YI p)) (paid_quote fuel b)
|DecCall k sh f l b=>plus(Some(YI p)) (plus(Ykic k sh f l) (paid_quote fuel b))
|panLang.Call(Some(None,None))f _=>if Yhm p then plus(Some(YI p)) (YkgU prices rate f)else None|_=>None end
else if floor_ok p then plain p else None end end.
Variables(root:prog 64) (start:state 64 F).
Variable YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Variable YL7:YiD root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yh f=Some(ps,(body,rt)) ->rate f=Some n ->Yb3 C root start body n.
Theorem paid_quote_ok fuel:forall p n,(forall q m,List.In(q,m)(marked_regions marks p) ->Yb3 C root start q m) ->paid_quote fuel p=Some n ->Yb3 C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Mk Q;[discriminate Q|cbn[paid_quote]in Q].
destruct(marks p)as[m0|]eqn:Em.
{ injection Q as<-;apply Mk;destruct p;cbn[marked_regions];rewrite Em;left;reflexivity. }
destruct(Ykib p);[|destruct(floor_ok p)eqn:Fl;[exact(Yyu C root start p n Fl(YP0 p n Q))|discriminate Q]].
destruct p;try discriminate Q;cbn[marked_regions]in Mk;rewrite Em in Mk.
- apply YhD in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Mk Q)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yb3 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yb3 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(YQ1 p1)eqn:Cp.
+destruct(floor_ok p1)eqn:Fl;[|discriminate Q];apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
destruct(paid_quote fuel p2)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
exact(YkiX C _ _ _ _ _ _ Fl(YP0 _ _ Qa) (fun s u M E=>Ykia s u p1 Cp M E) (IH _ _ M2 Qc)).
+apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- assert(M1:forall q m,List.In(q,m)(marked_regions marks p1) ->Yb3 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_introl In)))).
assert(M2:forall q m,List.In(q,m)(marked_regions marks p2) ->Yb3 C root start q m)by(intros q m In;exact(Mk q m(List.in_or_app _ _ _(or_intror In)))).
destruct(paid_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(paid_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgS C _ _ _ _ _ _ _(IH _ _ M1 Qa) (IH _ _ M2 Qb)).
- destruct o as[[[dst|] [hd|]]|];try discriminate Q.
lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YhD in Q as(x&y& [= <-] &Q& ->).
replace y with(y+0)by lia;refine(paid_call C _ _ _ _ _ _ _(Y03 C prices rate _ _ YL7 rate_ok _ _ Q)Pure _);intros ? ? ? ? Bad;discriminate Bad.
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
unfold Ykic in Qa;destruct(rate _)as[a0|]eqn:R.
+injection Qa as<-;exact(YkgT C _ _ _ _ _ _ _ _ _(fun ps body rt D=>rate_ok _ ps body rt a0 D R) (IH _ _ Mk Qb)).
+destruct(floor_ok _)eqn:Fl;[|discriminate Qa].
exact(YkiY C _ _ _ _ _ _ _ _ _(fun ps body rt D=>YL7 _ ps body rt a D Qa)Fl(IH _ _ Mk Qb)).
Qed.
End Quote.
End QFS.
Module QdKo.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S QCt QjZ QbM Qat QQ QJ QeO QkE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Definition Ykid(l:list((prog 64->bool)*N))c g b:option N:=match List.find(fun a=>fst a(While g b))l with Some a=>Some(snd a)|None=>counted_loop_extra c 2 g b end.
Definition YMN l c:=normal_quote_using(Ykid l c)c.
Section Marked.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition Ykie(l:list((prog 64->bool)*N)):Prop:=List.Forall(fun a=>forall p,fst a p=true ->Yb2 root start p(snd a))l.
Theorem YWN l c:YiD root start c ->Ykie l ->forall p n,YMN l c p=Some n ->Yb2 root start p n.
Proof.
intros Env Ls p n;apply YVu;[exact Env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
- intros extra E;unfold Ykid in E;destruct(List.find _ l)as[a|]eqn:Hit.
+injection E as<-;apply List.find_some in Hit as(In&Mk).
pose proof(proj1(List.Forall_forall _ _)Ls a In _ Mk)as B;intros s r t k R M Ev Ok W;pose proof(B s r t k R M Ev Ok W);lia.
+cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yaph(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(YW4 root start c 1 Env p price P)].
- destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Marked.
Section Row.
Variables(plain:prog 64->option N) (prices rate:mlstring->option N).
Definition flat_call key sh f args:option N:=if floor_ok(DecCall key sh f args panLang.Skip)then prices f else None.
Fixpoint row_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>if uses rate p then match p with|Seq a b=>plus(Some 1) (plus(row_quote fuel a) (row_quote fuel b))
|If _ a b=>match row_quote fuel a,row_quote fuel b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YI p)) (row_quote fuel b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YkgU prices rate f with Some n=>Some n|None=>flat_call key sh f args end) (row_quote fuel b))
|panLang.Call kind f _=>if Yhm p then plus(Some(YI p)) (plus(YkgU prices rate f)match kind with Some(_,Some(_,(_,h)))=>row_quote fuel h|_=>Some 0 end)else None|_=>None end
else if floor_ok p then plain p else None end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis YP0:forall p n,plain p=Some n ->Yb2 root start p n.
Hypothesis YL7:YiD root start prices.
Hypothesis rate_ok:Yea C root start rate.
Theorem row_quote_ok fuel:forall p n,row_quote fuel p=Some n ->Yb3 C root start p n.
Proof.
induction fuel as[|fuel IH];intros p n Q;[discriminate Q|cbn[row_quote]in Q].
destruct(uses rate p);[|destruct(floor_ok p)eqn:Fl;[exact(Yyu C root start p n Fl(YP0 p n Q))|discriminate Q]].
destruct p;try discriminate Q.
- apply YhD in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(row_quote fuel p1)as[a|]eqn:Qa;[|discriminate Q];destruct(row_quote fuel p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YkgS C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- lazymatch type of Q with(if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q]end.
apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
refine(paid_call C _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Qa)Pure _);intros dst tag key h ->;exact(IH _ _ Qb).
- apply YhD in Q as(x&y& [= <-] &Q& ->);apply YhD in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkgT C _ _ _ _ _ _ _ _ _(Y03 C prices rate root start YL7 rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QFS.YkiY C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(YL7 _ _ _ _ _ D Qa).
Qed.
End Row.
 
Definition row_price loops c l p:=row_quote(YMN loops c)c(Ycn l)400%nat p.
Fixpoint row_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yh f with Some(_,(p,_))=>match row_price loops c l p with Some n=>row_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque row_quote YMN Ycn.
Theorem Ykif loops c l p n:YiD root start c ->Ykie root start loops ->Yea C root start(Ycn l) ->row_price loops c l p=Some n ->Yb3 C root start p n.
Proof. intros E L R Q;unfold row_price in Q;exact(row_quote_ok _ c(Ycn l)C root start(YWN root start loops c E L)E R 400%nat p n Q). Qed.
Theorem Ykig loops c names:YiD root start c ->Ykie root start loops ->forall l m,Yea C root start(Ycn l) ->row_table loops c l names=Some m ->Yea C root start(Ycn m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[row_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(row_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YHG C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(Ykif loops c l p n E L R W).
Qed.
End Table.
End QdKo.
Module QpJ.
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
Import Qbb Qy2 Qaw QZ Qay Qap QaC Qdr Qak QaG QaL QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN QeP Qmf Qvo QcJ Qde Qac QbZ Qxp Qa0 QnJ Qje Qaa QbJ Qbc QzX Qnk QaE Qpn QcS QmB Qbk QCS Qil Qm9 QcW QaJ Qgd Qa1 QfN Quh QbR Qat QN QT QU QQ QbM QcB.
Import FrameIterationWork QJ Qx8 QtN QbH.
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX QcL QAG Qq4 Qek Qel Qke.
Open Scope N_scope.
Import QdK0 QJN QxQ QdK1 QdKH.
 
Definition YEY:N:=186509966605924430386.
Definition Ykih:N:=108292931407104013087.
Definition Ykii:N:=6000000000000100.
Definition Yht:list(mlstring*N):=[fact "destroy_storage" YEY;fact "htab_union_into" Ykih;fact "htab_truncate" (2^48);fact "state_restore" 27073245761285128199;fact "calculate_blob_gas_price" Ykii;fact "decode_witness_to_mpt" 8612008928130364014798].
Definition Ykij:list rng:=[(0,83);(86,239);(240,240);(241,241);(242,242);(243,243);(244,244);(245,245);(246,253);(254,2^64-1)].
Definition YfY(o:option N)n:bool:=match o with Some k=>k=?n|None=>false end.
Lemma Ygv o n:YfY o n=true ->o=Some n.
Proof. destruct o as[k|];[|discriminate];intro H;apply N.eqb_eq in H;subst k;reflexivity. Qed.
Definition Ykik:N:=1123001739358340616724.
Definition Ykil:N:=15224547099861900660579.
Definition Ykim:N:=32448573011986705955934.
Definition Ykin:N:=799777220828265598711050.
Definition Ykio:N:=96692463168492412501954300170.
Lemma Ykip:andb(andb(andb(YfY(Yke7 Yht[84;85]Ykij)Ykik) (YfY(YdL(YaW(Yc7 Yht))Ybu)Ykil)) (YfY(round_price Yht)Ykim))
(andb(YfY(YkeP Yht 2144)Ykin) (YfY(YkeP Yht(2^64))Ykio))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Yke7 Yc7 YaW normal_quote_using round_price YkeP Ybu.
Lemma totals:Yke7 Yht[84;85]Ykij=Some Ykik/\YdL(YaW(Yc7 Yht))Ybu=Some Ykil/\round_price Yht=Some Ykim/\
YkeP Yht 2144=Some Ykin/\YkeP Yht(2^64)=Some Ykio.
Proof.
pose proof Ykip as H;apply andb_true_iff in H as[H H2];apply andb_true_iff in H as[H H3];apply andb_true_iff in H as[H0 H1];apply andb_true_iff in H2 as[H4 H5].
exact(conj(Ygv _ _ H0) (conj(Ygv _ _ H1) (conj(Ygv _ _ H3) (conj(Ygv _ _ H4) (Ygv _ _ H5))))).
Qed.
Lemma YgH {F} root(start:state 64 F)f p n:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit f))=Some p ->Yb2 root start p n ->YbU root start(fact f n).
Proof. intros D B ps q sh E;cbn[fact fst snd]in*;rewrite E in D;cbn in D;injection D as<-;exact B. Qed.
 
 
End QpJ.
Module QVp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Import SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QV0 QbR Qat QaE Q5N QT Qsw.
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
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf QcS.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke.
Import list.
Import finite_map.
Import SourceSemantics.
Import QJN QpJ Qfg QeO QFS.
Open Scope N_scope.
 
Local Opaque evaluate source_work.
Section Loop.
Context {F:Type}.
Variable C:N.
Lemma Ykiq root(start:state 64 F)price:Yb3 C root start YEl price ->Yb3 C root start YOs(YI YOs+(YI YOs+price)*Yjt 120).
Proof.
intros Price s Re M H.
set(rank:=fun st:state 64 F=>1+match eval st YauF with Some(Val(Word w))=>Ywv w 120|_=>0 end).
set(g:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change(reached root start(While g YEl)s)in Re.
assert(P:Yff C s(While g YEl) (YI(While g YEl)+(YI(While g YEl)+price)*rank s)).
{ refine(paid_rounds C root start g YEl(fun st n=>n=rank st)price Price _(rank s)s Re M H eq_refl).
intros st n v res u _ Map ->G NZ Cl Run Ok.
destruct(Ya0S _ _ _ _ G NZ)as(i&I&Rng).
pose proof(YhO(strlit "i")YEl 1 eq_refl(dec_clock st)i I)as Delta;rewrite Run in Delta.
destruct res as[rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(YauG(dec_clock st)u Map Run)as(w&A&Room).
destruct(Ya7G(dec_clock st) (strlit "auths") (strlit "i")120 _ A)as(p&idx&P&Ix&Eq);injection Eq as ->.
change(Ya st(strlit "i")idx)in Ix;unfold Ya in Ix;rewrite I in Ix;injection Ix as<-.
pose proof(YhO(strlit "auths")YEl 0 eq_refl(dec_clock st)p P)as Same;rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(rank u);split;[|reflexivity].
unfold rank,YauF;rewrite(YuA u _ _ _ _ 120 Same Delta),Ya9g.
change(1*120)with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold YauF in A;rewrite A;apply N.add_lt_mono_l,YauH,Room. }
change(Yff C s(While g YEl) (YI(While g YEl)+(YI(While g YEl)+price)*Yjt 120)).
assert(Le:rank s<=Yjt 120).
{ unfold rank,Yjt;destruct(eval s _)as[[[w]| |]|];try lia;unfold Ywv;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
intros r t k E Nt W;destruct(P r t k E Nt W)as[X Y];split;[|exact Y].
eapply N.le_trans;[exact X|apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,Le].
Qed.
End Loop.
Definition loop_mark n(p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Example loop_regions n:marked_regions(loop_mark n)Y2O=[(YOs,n)].
Proof. reflexivity. Qed.
Definition no_mark(_:prog 64):option N:=None.
Definition no_rate(_:mlstring):option N:=None.
Definition YE8 m p:option N:=option_map rc(cost(known m sharp_rows)YgN 40 p[]).
Definition Ykir C m p:option N:=paid_quote C(YE8 m) (YaW m)no_rate no_mark 60 p.
Definition Ykis C m f:option N:=if bool_decide(f=strlit "set_code")then Ykir C m(Yi guestFn_set_code)else
if bool_decide(f=strlit "increment_nonce")then Ykir C m(Yi guestFn_increment_nonce)else None.
Definition item_rate C m:option N:=paid_quote C(YE8 m) (YaW m) (Ykis C m)no_mark 60 YEl.
Definition Ykit C m:option N:=match item_rate C m with None=>None|Some n=>paid_quote C(YE8 m) (YaW m) (Ykis C m) (loop_mark(YI YOs+(YI YOs+n)*Yjt 120))60 Y2O end.
Local Opaque YsM sharp_rows YgN Yh paid_quote.
Section Delegation.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable C:N.
Variable m:Yos.
Hypothesis Env:YiD root start(YaW m).
Lemma Ykiu p n:YE8 m p=Some n ->Yb2 root start p n.
Proof.
intro Q;unfold YE8 in Q;destruct(cost _ _ _ _ _)as[o|]eqn:B;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
exact(Yajh root start YsM YgN YMM Yke4 sharp_rows _ 40 _ o(YVO F)Env B).
Qed.
Lemma Ykiv:forall p,marked_regions no_mark p=[].
Proof.
fix IH 1;intro p;destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];cbn[marked_regions no_mark];try reflexivity;try exact(IH p);try(rewrite(IH p1),(IH p2);reflexivity).
destruct kind as[[dst[[tag[key hd]]|]]|];[exact(IH hd)|reflexivity|reflexivity].
Qed.
Lemma no_regions p q n:List.In(q,n) (marked_regions no_mark p) ->False.
Proof. rewrite Ykiv;exact(fun H=>H). Qed.
Lemma Ykiw p n:Ykir C m p=Some n ->Yb3 C root start p n.
Proof.
intro Q;unfold Ykir in Q.
assert(R:forall f ps b rt n0,FLOOKUP Yh f=Some(ps,(b,rt)) ->no_rate f=Some n0 ->Yb3 C root start b n0)by(intros ? ? ? ? ? _ Bad;discriminate Bad).
assert(N0:forall q k,List.In(q,k) (marked_regions no_mark p) ->Yb3 C root start q k)by(intros q k In;destruct(no_regions _ _ _ In)).
exact(paid_quote_ok C(YE8 m) (YaW m)no_rate no_mark root start Ykiu Env R 60%nat p n N0 Q).
Qed.
Lemma Ykix:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "set_code"))=Some(Yi guestFn_set_code).
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "increment_nonce"))=Some(Yi guestFn_increment_nonce).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykiy f ps body rt n:FLOOKUP Yh f=Some(ps,(body,rt)) ->Ykis C m f=Some n ->Yb3 C root start body n.
Proof.
intros D Q;unfold Ykis in Q;destruct(bool_decide(f=strlit "set_code"))eqn:E1.
- apply bool_decide_spec in E1;subst f;pose proof Ykix as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykiw _ _ Q).
- destruct(bool_decide(f=strlit "increment_nonce"))eqn:E2;[|discriminate Q].
apply bool_decide_spec in E2;subst f;pose proof nonce_decl as X;rewrite D in X;cbn[option_map fst snd]in X;injection X as ->;exact(Ykiw _ _ Q).
Qed.
Local Opaque paid_quote Y2O YOs YEl.
Theorem Ykiz n:Ykit C m=Some n ->Yb3 C root start(Yi guestFn_set_delegation)n.
Proof.
intro Q;unfold Ykit in Q;destruct(item_rate C m)as[k|]eqn:I;[|discriminate Q].
assert(Item:Yb3 C root start YEl k).
{ assert(N0:forall q j,List.In(q,j) (marked_regions no_mark YEl) ->Yb3 C root start q j)by(intros q j In;destruct(no_regions _ _ _ In)).
unfold item_rate in I;exact(paid_quote_ok C(YE8 m) (YaW m) (Ykis C m)no_mark root start Ykiu Env Ykiy 60%nat YEl k N0 I). }
set(l:=YI YOs+(YI YOs+k)*Yjt 120)in Q.
assert(N1:forall q j,List.In(q,j) (marked_regions(loop_mark l)Y2O) ->Yb3 C root start q j).
{ intros q j In;rewrite loop_regions in In;destruct In as[In|[]];apply pair_equal_spec in In as[<- <-];exact(Ykiq C root start k Item). }
exact(paid_quote_ok C(YE8 m) (YaW m) (Ykis C m) (loop_mark l)root start Ykiu Env Ykiy 60%nat Y2O n N1 Q).
Qed.
End Delegation.
Definition Ykj0:N:=200000000000000000000.
Definition Ykj1:N:=2656835289917417610171770.
Lemma rate_checked:YfY(Ykit Ykj0(YkeN Yht))Ykj1=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykit YkeN.
 
End QVp.
Module QUE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Import QbHo QAS Qap Qh2 QvT.
Import QbHn QbHp QKY Qwd QB3 QdN QhC QbBg Qbe QB2 Qor Qah Qbn.
Import QJb Qj2 Qgq Qfa Qei QZ QFy.
Import extra.
Import panProps.
Import Qei Qbe Qwd QKY QB3 QbHb QbHm QbEk QbHc QbEl QbHn QbHq QJb QbBg QY QT Qag Qa2 Qj2 Qfa FirstDirectRows Qb9C Qvl QZ Qap Qh2 Qor QdE Qa6 QB2 Qfb Qg2 QdT QJ QdN QhC SiteTracker Qaz Qbv Qad.
Import Qbu Qds Qir Qao QN QfN QaU QDU QcJ Qf9 Qab QFy QdBY QU QcA Qs0 Qih QdU Qio Qaw Qam QQ QaF QOA.
Import lemmas.
Import QcL QOA QMa Qpn QaE QcS Qat QbM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Section Priced.
Variable leaf:prog 64->bool.
Variable least:N.
Definition Ykj2(i:option(N*N)):bool:=match i with Some(l,_)=>least<=?l|None=>false end.
Fixpoint pays_by(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&Ykj2(erange 6 env e)
|Seq a b=>pays_by env a|| (no_return a&&pays_by(after env a)b)
|If _ a b=>pays_by env a&&pays_by env b|Dec x _ e b=>pays_by(put env x(erange 6 env e))b|DecCall x _ f args b=>pays_by(put env x(Y2i f(List.map(erange 6 env)args)))b|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,YeN leaf callee p=true ->lreach root start p x ->I o x ->evaluate(p,x)=(r,y) ->YaX r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->Yhn root start(I o)(DecCall k sh f args q)f args.
Theorem Ykj3 p:forall env o x r y,YeN leaf callee p=true ->pays_by env p=true ->lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+least<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[pays_by]in Pay;lazymatch type of Pay with(if leaf ?q then _ else _)=true=>destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[YeN]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(Yju6 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju9 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right(YjuD p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.leb_le in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(Yju9 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y2i f(List.map(erange 6 env)args)))next)end.
{ refine(Yju6 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjuB x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+least<=spendable u ev)in Drop;change(spendable v ev+least<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
 
Variable table:mlstring->option N.
Fixpoint early(env:ranges)(p:prog 64):option N:=match YdL table p with Some n=>Some n|None=>if leaf p then None else match p with|Seq a b=>Yji 1(if pays_by env a then early env a else YoM(YdL table a)(early(after env a)b))
|If e a b=>Yji(YI p)(YzA N.max(early env a)(early env b))
|Dec x _ e b=>Yji(YI p)(early(put env x(erange 6 env e))b)
|DecCall x _ f args b=>Yji(YI p)(YoM(table f)(early(put env x(Y2i f(List.map(erange 6 env)args)))b))
|_=>None end end.
Hypothesis prices:@Ydt F table.
Hypothesis poor:spendable start ev<least.
Lemma Ykj4(a b:N):Some a=Some b ->b=a.
Proof. congruence. Qed.
Lemma quoted p x r y n k:YdL table p=Some n ->lreach root start p x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YI p x=Some k ->k<=n.
Proof using M prices.
intros Q At Run Nt W;exact(Ye8 table prices p n Q x r y k(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Run Nt W).
Qed.
Theorem Ykj5 p:forall env x r y n k,YeN leaf callee p=true ->early env p=Some n ->lreach root start p x ->fits env x ->I start x ->evaluate(p,x)=(r,y) ->r<>Some TimeOut ->source_work YI p x=Some k ->k<=n.
Proof using M Fr move here bound phrase calls prices poor.
induction p;intros env x r y n k Check Quote At Fit Own Run Nt W;cbn[early]in Quote;lazymatch type of Quote with(match YdL table ?q with _=>_ end)=_=>destruct(YdL table q)as[w|]eqn:Q;[injection Quote as Quote;subst n;exact(quoted q x r y w k Q At Run Nt W)|clear Q]end;lazymatch type of Quote with(if leaf ?q then _ else _)=_=>destruct(leaf q)eqn:Hit;[discriminate Quote|];cbn[YeN]in Check;rewrite Hit in Check end;try discriminate Quote.
- lazymatch type of Quote with context[early ?e2 p]=>destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj4 in Quote;subst n.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run,W;[|injection W as<-;lia].
destruct(bool_decide _)eqn:Shape in Run,W;[apply bool_decide_spec in Shape|injection W as<-;lia].
rewrite<-Ya7 in W.
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run,W end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- _.
destruct(YaL YI p en)as(j&J);rewrite J in W;injection W as<-.
refine(proj1(N.add_le_mono_l _ _ _)_).
refine(IHp _ en q u a j Check A(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move start x en eq_refl eq_refl eq_refl Own)Body Nt J).
refine(Yju6 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju9 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run,W;rewrite<-?Ya7 in W;destruct(YaL YI p1 x)as(j&J);rewrite J in W.
+injection Run as<- <-;injection W as<-;change(1+j<=n).
destruct(pays_by env p1)eqn:Pay.
*destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];apply Ykj4 in Quote;subst n.
pose proof(IHp1 env x _ u a j A E1 Left Fit Own L Nt J);lia.
*destruct(YdL table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]in Quote;[|discriminate Quote];apply Ykj4 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L Nt J);lia.
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase start p1 x None u A Left Own L Logic.I)as Mid.
destruct(YaL YI p2 u)as(h&H);rewrite H in W;injection W as<-;change(1+(j+h)<=n).
destruct(pays_by env p1)eqn:Pay.
*exfalso;pose proof(Ykj3 p1 env start x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _ Own))as Le;lia.
*destruct(YdL table p1)as[a|]eqn:Q1;[|discriminate Quote];destruct(early _ p2)as[b|]eqn:E2 in Quote;[|discriminate Quote];apply Ykj4 in Quote;subst n.
pose proof(quoted p1 x _ u a j Q1 Left L ltac:(discriminate)J).
pose proof(IHp2 _ u r y b h B E2 Right(YjuD p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Nt H);lia.
- apply andb_true_iff in Check as(A&B).
destruct(early env p1)as[a|]eqn:E1;[|discriminate Quote];destruct(early env p2)as[b|]eqn:E2;[|discriminate Quote];apply Ykj4 in Quote;subst n.
rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]|fs|nm fs]|]eqn:V in Run,W;try solve[injection W as<-;lia].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On,W;rewrite<-Ya7 in W;lazymatch type of Run with evaluate(?q,_)=_=>destruct(YaL YI q x)as(j&J);rewrite J in W;injection W as<- end.
+pose proof(IHp1 env x r y a j A E1 On Fit Own Run Nt J);lia.
+pose proof(IHp2 env x r y b j B E2 On Fit Own Run Nt J);lia.
- lazymatch type of Quote with context[YoM(table ?f)(early ?e2 p)]=>destruct(table f)as[c|]eqn:Price;[|discriminate Quote];destruct(early e2 p)as[a|]eqn:A;[|discriminate Quote]end;apply Ykj4 in Quote;subst n.
apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run,W;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run,W;[|injection W as<-;lia].
destruct(clock x=?0)eqn:Tick in Run,W;[injection W as<-;lia|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run;rewrite<-?Ya7 in W.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);pose proof(calls start key sh f args p K)as Call;assert(Known:exists ps,FLOOKUP Yh f=Some(ps,(body,rt)))end.
{ unfold lookup_code in Lookup;rewrite(proj1 Mx)in Lookup.
lazymatch type of Lookup with context[FLOOKUP Yh ?f]=>destruct(FLOOKUP Yh f)as[[ps[b0 r0]]|]in Lookup|- *;[|discriminate Lookup]end.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- _<-;eauto. }
destruct Known as(ps&Known).
destruct(YaL YI body(set_locals ls(dec_clock x)))as(j&J);rewrite J in W.
destruct(evaluate(body,set_locals ls(dec_clock x)))as[ret u]eqn:E in Run,W.
assert(Fine:ret<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
pose proof(prices _ _ _ _ _ Known Price _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))E Fine J)as Body.
destruct ret as[[| | | |value|tag exn|evt]|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(_&&_)%bool eqn:Shape in Run,W;[|injection W as<-;lia].
apply andb_true_iff in Shape as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run,W end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- _.
destruct(YaL YI p next)as(h&H);rewrite H in W;injection W as<-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E S1 S2))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At Own Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>assert(FitNext:fits(put env key(Y2i f(List.map(erange 6 env)args)))next)end.
{ refine(Yju6 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(YjuB x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ next q v a h B A AtNext FitNext(move start u next eq_refl eq_refl eq_refl Mid)Post Nt H);lia.
Qed.
End Priced.
 
Theorem Ykj6 {F}least(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:mapped h ->YH ev ->
(forall o site f args,callee f=true ->YN site f args ->Yhn p h(YJI h ev rec o)site f args) ->YeN Yqe callee p=true ->pays_by Yqe least env p=true ->fits env h ->YhG h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+least<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(Ykj3 Yqe least p h ev callee(YJI h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(YjuE h ev rec o x y Eq).
- intros o x W;exact(YjuF h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QhC.YdiH p h(YJI h ev rec o)(YjuE h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
 
End QUE.
